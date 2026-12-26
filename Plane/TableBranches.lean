import Plane.PolynomialMonodromy
import Plane.AlgebraicCharacteristic

/-! # Revision cost of the preliminary tests

For a finite table the preliminary tests can be run to completion
before giving a prediction. This keeps the bound for the monodromic
case unchanged. The three geometric procedures below are explicit
hypotheses.
-/
noncomputable section
namespace Plane.AlgebraicSeries
open Filter LocalFlow Evolution.PolynomialChart Return.Predictor

structure TableTests (d : ℕ) where
  isolated : ℕ → Bool
  incoming : ℕ → Bool
  outgoing : ℕ → Bool
  stable : ℕ → Bool
  iso_comp : Computable isolated
  in_comp : Computable incoming
  out_comp : Computable outgoing
  stable_comp : Computable stable
  iso : ∀ e, isolated e = true ↔ Cycle.Isolated (tableField d e)
  in_ok : ∀ e, Cycle.Isolated (tableField d e) →
    (incoming e = true ↔ Characteristic (tableField d e))
  out_ok : ∀ e, Cycle.Isolated (tableField d e) →
    (outgoing e = true ↔ Characteristic (-tableField d e))
  arms : ∀ e, ¬ Cycle.Isolated (tableField d e) →
    (stable e = true ↔ ODE.LS (tableField d e))

def AllTables (d B : ℕ) :=
  ∃ G : ℕ → ℕ → Bool × Bool, Computable₂ G ∧ ∀ e,
    (∀ᶠ n in atTop, Correct (ODE.LS (tableField d e)) (ODE.LAS (tableField d e)) (G e n)) ∧
    (Changes (G e)).Finite ∧ (Changes (G e)).ncard ≤ 1 + B

theorem all_tables {d B : ℕ} (T : TableTests d) (hp : TablePrediction d B) :
    AllTables d B := by
  obtain ⟨G,hG,hc⟩ := hp
  let S (e n : ℕ) :=
    bif T.isolated e then
      bif T.outgoing e then (false,false) else
        bif T.incoming e then (true,true) else G e n
    else (T.stable e,false)
  have hs : Computable₂ S := by
    exact Computable.cond (T.iso_comp.comp .fst)
      (Computable.cond (T.out_comp.comp .fst) (.const _)
        (Computable.cond (T.in_comp.comp .fst) (.const _) hG.to_comp))
      ((T.stable_comp.comp .fst).pair (.const false))
  refine ⟨S,hs,fun e => ?_⟩
  have trivial_case (v : Bool × Bool) (he : ∀ n, S e n = v)
      (hv : Correct (ODE.LS (tableField d e)) (ODE.LAS (tableField d e)) v) :
      (∀ᶠ n in atTop, Correct (ODE.LS (tableField d e)) (ODE.LAS (tableField d e)) (S e n)) ∧
      (Changes (S e)).Finite ∧ (Changes (S e)).ncard ≤ 1+B := by
    have hn : Changes (S e) = ∅ := by ext n; simp [Changes,he]
    exact ⟨Eventually.of_forall fun n => (he n).symm ▸ hv,by simp [hn]⟩
  have hl : LocallyLipschitz (tableField d e) := (raw_regular _ _).locallyLipschitz
  have hz : tableField d e 0 = 0 := raw_zero _ _
  by_cases hi : Cycle.Isolated (tableField d e)
  · have ht := (T.iso e).mpr hi
    by_cases ho : Characteristic (-tableField d e)
    · have hn := outgoing hl hz ho
      apply trivial_case (false,false) (by simp [S,ht,(T.out_ok e hi).mpr ho])
      simp [Correct,hn,show ¬ ODE.LAS (tableField d e) from fun h => hn h.1]
    have hout := Bool.eq_false_iff.mpr (mt (T.out_ok e hi).mp ho)
    by_cases hu : Characteristic (tableField d e)
    · obtain ⟨P,hP⟩ := polynomial_table d
      have ha := incoming hl hz hi (hP e).analytic hu ho
      apply trivial_case (true,true) (by simp [S,ht,hout,(T.in_ok e hi).mpr hu])
      simp [Correct,ha,ha.1]
    have hin := Bool.eq_false_iff.mpr (mt (T.in_ok e hi).mp hu)
    have he : S e = G e := by funext n; simp [S,ht,hout,hin]
    rw [he]
    exact hc e ⟨hi,hu,ho⟩
  have ht := Bool.eq_false_iff.mpr (mt (T.iso e).mp hi)
  apply trivial_case (T.stable e,false) (by simp [S,ht])
  exact ⟨T.arms e hi,by simp [nonisolated hl hi]⟩

end Plane.AlgebraicSeries
