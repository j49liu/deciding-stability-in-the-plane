import Plane.FoliateCharacteristic
import Plane.TableBranches

/-!
# Characteristic tests for a finite polynomial table

The isolation decision tells us when to run the two characteristic
decisions. The Lyapunov stability decision on the complementary domain
completes the table of preliminary tests.
-/
noncomputable section
namespace Plane.AlgebraicSeries
open Euler.Net Search Filter Evolution.PolynomialChart Return.Predictor

theorem table_untailed (d : ℕ) :
    ∃ g : Isolates.Graph, Isolates.Enumerable g ∧
      ∀ e, ∃ A, Guess.Untailed g e A (pointField (tableField d e)) := by
  obtain ⟨P,hP⟩ := polynomial_table d
  refine ⟨P.coeff,P.coeff_re,fun e => ?_⟩
  obtain ⟨A,hA⟩ := hP e
  exact ⟨A,hA.toCoefficients,hA.zero,Eventually.of_forall hA.represents⟩

private theorem total_test {D P : ℕ → Prop} (hd : ComputablePred D) (hp : DecidesOn D P) :
    ∃ v : ℕ → Bool, Computable v ∧ ∀ e, D e → (v e = true ↔ P e) := by
  classical
  obtain ⟨k,hk,he⟩ := hp
  let v (e : ℕ) := decide (D e ∧ P e)
  refine ⟨v,?_,fun e h => by simp [v,h]⟩
  have hc : Computable₂ (fun _ n : ℕ => decide (n = 1)) :=
    (Primrec.eq.comp .snd (.const 1)).computablePred.decide
  apply (Partrec.cond hd.decide (hk.map hc) (Computable.const false).partrec).of_eq
  intro e
  by_cases h : D e
  · have hh := Part.eq_some_iff.mpr (he e h)
    by_cases h' : P e <;> simp [v,h,h',hh,Rates.bit]
  simp [v,h]

variable {d B : ℕ}

theorem table_characteristics (d : ℕ) :
    DecidesOn (fun e => Cycle.Isolated (tableField d e))
      (fun e => Characteristic (-tableField d e)) ∧
    DecidesOn (fun e => Cycle.Isolated (tableField d e))
      (fun e => Characteristic (tableField d e)) := by
  obtain ⟨g,hg,ht⟩ := table_untailed d
  exact Guess.characteristic hg (fun e _ => ht e) (fun _ h => h)

theorem table_tests (hi : ComputablePred (fun e => Cycle.Isolated (tableField d e)))
    (hs : DecidesOn (fun e => ¬ Cycle.Isolated (tableField d e))
      (fun e => ODE.LS (tableField d e))) : Nonempty (TableTests d) := by
  classical
  obtain ⟨ho,hc⟩ := table_characteristics d
  obtain ⟨O,hO,hout⟩ := total_test hi ho
  obtain ⟨I,hI,hin⟩ := total_test hi hc
  obtain ⟨S,hS,hstab⟩ := total_test hi.not hs
  exact ⟨⟨_,I,O,S,hi.decide,hI,hO,hS,fun _ => decide_eq_true_iff,hin,hout,hstab⟩⟩

theorem all_tables_of_decisions (hi : ComputablePred (fun e => Cycle.Isolated (tableField d e)))
    (hs : DecidesOn (fun e => ¬ Cycle.Isolated (tableField d e))
      (fun e => ODE.LS (tableField d e))) (hp : TablePrediction d B) : AllTables d B :=
  all_tables (table_tests hi hs).some hp

/-- Correctness is required on every isolated input. The bound on changes
holds on every input, including the constant fallback outside the promise. -/
def IsolatedTables (d B : ℕ) :=
  ∃ G : ℕ → ℕ → Bool × Bool, Computable₂ G ∧ ∀ e,
    (Cycle.Isolated (tableField d e) →
      ∀ᶠ n in atTop, Correct (ODE.LS (tableField d e)) (ODE.LAS (tableField d e)) (G e n)) ∧
    (Changes (G e)).Finite ∧ (Changes (G e)).ncard ≤ 1 + B

theorem isolated_tables (hi : ComputablePred (fun e => Cycle.Isolated (tableField d e)))
    (hp : TablePrediction d B) : IsolatedTables d B := by
  classical
  obtain ⟨ho,hc⟩ := table_characteristics d
  obtain ⟨O,hO,hout⟩ := total_test hi ho
  obtain ⟨I,hI,hin⟩ := total_test hi hc
  obtain ⟨G,hG,hpred⟩ := hp
  let S (e n : ℕ) :=
    bif decide (Cycle.Isolated (tableField d e)) then
      bif O e then (false,false) else bif I e then (true,true) else G e n
    else (false,false)
  have hs : Computable₂ S :=
    Computable.cond (hi.decide.comp .fst)
      (Computable.cond (hO.comp .fst) (.const _)
        (Computable.cond (hI.comp .fst) (.const _) hG.to_comp))
      (.const _)
  refine ⟨S,hs,fun e => ?_⟩
  have constant (v : Bool × Bool) (he : ∀ n, S e n = v)
      (hv : Cycle.Isolated (tableField d e) →
        Correct (ODE.LS (tableField d e)) (ODE.LAS (tableField d e)) v) :
      (Cycle.Isolated (tableField d e) → ∀ᶠ n in atTop,
        Correct (ODE.LS (tableField d e)) (ODE.LAS (tableField d e)) (S e n)) ∧
      (Changes (S e)).Finite ∧ (Changes (S e)).ncard ≤ 1+B := by
    have hn : Changes (S e) = ∅ := by ext n; simp [Changes,he]
    exact ⟨fun h => Eventually.of_forall fun n => (he n).symm ▸ hv h,by simp [hn]⟩
  by_cases h : Cycle.Isolated (tableField d e)
  · have hl : LocallyLipschitz (tableField d e) := (raw_regular _ _).locallyLipschitz
    have hz : tableField d e 0 = 0 := raw_zero _ _
    by_cases h₁ : Characteristic (-tableField d e)
    · have hn := outgoing hl hz h₁
      refine constant (false,false) (by simp [S,h,(hout e h).mpr h₁]) ?_
      simp [Correct,hn,show ¬ ODE.LAS (tableField d e) from fun hh => hn hh.1]
    have ho' := Bool.eq_false_iff.mpr (mt (hout e h).mp h₁)
    by_cases h₂ : Characteristic (tableField d e)
    · obtain ⟨P,hP⟩ := polynomial_table d
      have ha := incoming hl hz h (hP e).analytic h₂ h₁
      refine constant (true,true) (by simp [S,h,ho',(hin e h).mpr h₂]) ?_
      simp [Correct,ha,ha.1]
    have hi' := Bool.eq_false_iff.mpr (mt (hin e h).mp h₂)
    have he : S e = G e := by funext n; simp [S,h,ho',hi']
    rw [he]
    obtain ⟨hh,hb⟩ := hpred e ⟨h,h₂,h₁⟩
    exact ⟨fun _ => hh,hb⟩
  exact constant (false,false) (by simp [S,h]) (fun he => (h he).elim)

theorem isolated_table_uniform (hi : ComputablePred (fun e => Cycle.Isolated (tableField d e)))
    (u : Hilbert16.ODE.Uniform) : ∃ B, IsolatedTables d B := by
  obtain ⟨B,hB⟩ := table_uniform u d
  exact ⟨B,isolated_tables hi hB⟩

end Plane.AlgebraicSeries
