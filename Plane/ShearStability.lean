import Plane.ShearRawStep
import Plane.ArmDecision

/-!
# Stability from the characteristic and boundary decisions

Negating a chain changes only its output expressions. Prepending a
canceling pair of words makes the transformed code injective, so the
argument also applies to promise domains with arbitrary input codes.
-/

noncomputable section
namespace Plane.Chain
open AlgebraicSeries Search Euler.Net Filter Topology
open Foliate.Route (literal minusName literal_eval literal_pr)

private def negated (e : ℕ) (p : Poly) : Poly :=
  [[e]] ++ times (literal e minusName) ([[e]] ++ p)

def reverseCode (e : ℕ) :=
  Encodable.encode ((get e).1,negated e (field e 0),negated e (field e 1))

theorem reverseCode_pr : Primrec reverseCode := by
  have ht : Primrec (fun e : ℕ => [[e]]) :=
    Primrec.list_cons.comp (Primrec.list_cons.comp .id (.const [])) (.const [])
  have hp (i : Fin 2) := Primrec.list_append.comp ht (times_pr.comp
    (literal_pr.comp .id (.const minusName)) (Primrec.list_append.comp ht (field_pr .id i)))
  exact Primrec.encode.comp ((Primrec.fst.comp get_pr).pair ((hp 0).pair (hp 1)))

private theorem reverse_get (e : ℕ) :
    get (reverseCode e) = ((get e).1,negated e (field e 0),negated e (field e 1)) := by
  simp [get,reverseCode]

theorem reverse_injective : Function.Injective reverseCode := by
  intro a b he
  have hh := congrArg (fun n => (get n).2.1) he
  simp only [reverse_get,negated,List.singleton_append,List.cons.injEq] at hh
  exact hh.1.1

theorem Input.reverse {e : ℕ} {V : ℂ → ℂ} (h : Input e V) : Input (reverseCode e) (-V) := by
  obtain ⟨⟨v,hv,he⟩,hz⟩ := h
  have hs : System (reverseCode e) v := by
    refine ⟨hv.analytic,fun i => ?_,fun i => ?_⟩
    · simp only [initial,row,reverse_get]
      exact hv.init i
    simp only [row,reverse_get]
    exact hv.equation i
  refine ⟨⟨v,hs,?_⟩,by simp [hz]⟩
  have hm : Isolates.Level.read minusName = -1 := by
    simpa [minusName,Isolates.Level.read] using (Focal.Exact.algebraicNames.rat (-1)).choose_spec
  have hf (k : Fin 2) : field (reverseCode e) k = negated e (field e k) := by
    fin_cases k <;> simp [field,reverse_get]
  filter_upwards [he,literal_eval hv minusName] with z he hn k
  change value (fun i => v i z) _ = _ at hn
  rw [pointField_neg,Pi.neg_apply,Pi.neg_apply,he,hf,negated,value_append,times_value,
    value_append,hn,hm]
  ring

variable {D : ℕ → Prop} {V : ℕ → ℂ → ℂ}

/-- Apply a decision on chain codes to a computable injective encoding
of any family of inputs. The inverse occurs only in the specification. -/
theorem decision_pullback_on {I : ℕ → (ℂ → ℂ) → Prop}
    {P : (ℂ → ℂ) → Prop} {code : ℕ → ℕ}
    (hc : ∀ {D : ℕ → Prop} {V : ℕ → ℂ → ℂ},
      (∀ e, D e → I e (V e)) → DecidesOn D (fun e => P (V e)))
    (hp : Computable code) (hi : Function.Injective code)
    (h : ∀ i, D i → I (code i) (V i)) : DecidesOn D (fun i => P (V i)) := by
  let W := V ∘ Function.invFun code
  have hw (i : ℕ) : W (code i) = V i := congrArg V (Function.leftInverse_invFun hi i)
  have hv : ∀ e, e ∈ code '' {i | D i} → I e (W e) := by
    rintro _ ⟨i,hi,rfl⟩
    rw [hw]
    exact h i hi
  obtain ⟨k,hk,he⟩ := hc hv
  refine ⟨_,hk.comp hp,fun i h => ?_⟩
  have hy : P (W (code i)) ↔ P (V i) := by rw [hw]
  by_cases hh : P (V i) <;> simpa [Rates.bit,hy,hh] using he _ ⟨i,h,rfl⟩

theorem decision_pullback {P : (ℂ → ℂ) → Prop} {code : ℕ → ℕ}
    (hc : ∀ {D : ℕ → Prop} {V : ℕ → ℂ → ℂ},
      (∀ e, D e → Input e (V e)) → DecidesOn D (fun e => P (V e)))
    (hp : Computable code) (hi : Function.Injective code)
    (h : ∀ i, D i → Input (code i) (V i)) : DecidesOn D (fun i => P (V i)) :=
  decision_pullback_on (I := Input) hc hp hi h

abbrev IncomingDecision : Prop :=
  ∀ {D : ℕ → Prop} {V : ℕ → ℂ → ℂ},
    (∀ e, D e → Input e (V e)) → DecidesOn D (fun e => Characteristic (V e))

namespace IncomingDecision

theorem both (hc : IncomingDecision) (h : ∀ e, D e → Input e (V e)) :
    DecidesOn D (fun e => Characteristic (-V e)) ∧
      DecidesOn D (fun e => Characteristic (V e)) :=
  ⟨decision_pullback (P := Characteristic) (V := fun e => -V e) hc reverseCode_pr.to_comp
    reverse_injective (fun e he => (h e he).reverse),hc h⟩

theorem nonisolated (hc : IncomingDecision) (h : ∀ e, D e → Input e (V e))
    (hi : ∀ e, D e → ¬ Cycle.Isolated (V e)) : DecidesOn D (fun e => ODE.LS (V e)) :=
  (nonisolated_decision_iff h hi).mpr (restrict_decision (hc.both h).1 (fun _ he => he.1))

theorem nonisolated_coded (hc : IncomingDecision) {code : ℕ → ℕ}
    (hp : Computable code) (hi : Function.Injective code)
    (h : ∀ i, D i → Input (code i) (V i))
    (hn : ∀ i, D i → ¬ Cycle.Isolated (V i)) : DecidesOn D (fun i => ODE.LS (V i)) :=
  decision_pullback_on (I := fun e X => Input e X ∧ ¬ Cycle.Isolated X) (P := ODE.LS)
    (fun h => hc.nonisolated (fun e he => (h e he).1) (fun e he => (h e he).2))
    hp hi (fun i hd => ⟨h i hd,hn i hd⟩)

theorem ls_iff (hc : IncomingDecision) (h : ∀ e, D e → Input e (V e)) :
    DecidesOn D (fun e => ODE.LS (V e)) ↔
      DecidesOn (fun e => D e ∧ Monodromic (V e)) (fun e => ODE.LS (V e)) := by
  rw [ls_decision_iff h]
  exact and_iff_left (restrict_decision (hc.both h).1 (fun _ he => he.1.1))

theorem off_monodromy (hc : IncomingDecision) (h : ∀ e, D e → Input e (V e))
    (hm : ∀ e, D e → ¬ Monodromic (V e)) :
    DecidesOn D (fun e => ODE.LS (V e)) ∧ DecidesOn D (fun e => ODE.LAS (V e)) := by
  refine ⟨(hc.ls_iff h).mpr ?_,las_off_monodromy h hm⟩
  exact negative fun e he => (hm e he.1 he.2).elim

private theorem prediction_test {P : ℕ → Prop} (h : DecidesOn D P) : Guess.Test D P := by
  obtain ⟨k,hk,he⟩ := h
  have ha : REPred (fun p : ℕ × ℕ => p.2 = 1) :=
    (Primrec.eq.comp .snd (.const 1)).computablePred.to_re
  unfold REPred at ha
  apply Guess.test_of_re
  refine ⟨_,(hk.bind ha.to₂).dom_re,fun e hd => ?_⟩
  have hh := Part.eq_some_iff.mpr (he e hd)
  by_cases hp : P e <;>
    simp [Part.dom_iff_mem,Part.mem_assert_iff,hh,Rates.bit,hp]

theorem predictions_of_isolated (hc : IncomingDecision) (h : ∀ e, D e → Input e (V e))
    (hp : Guess.Predictions (fun e => D e ∧ Cycle.Isolated (V e)) V) :
    Guess.Predictions D V := by
  apply Guess.split (Guess.test_of_re (Guess.isolation graph_re (compile h))) hp
  obtain ⟨T,hT,ht⟩ := prediction_test (hc.nonisolated (V := V)
    (D := fun e => D e ∧ ¬ Cycle.Isolated (V e)) (fun e he => h e he.1) (fun _ he => he.2))
  refine ⟨fun i n => (T i n,false),Primrec.pair hT (.const false),fun i hi => ?_⟩
  obtain ⟨A,hA⟩ := compile h i hi.1
  filter_upwards [ht i hi] with n hn
  exact ⟨hn,by simp [hA.cases.1 hi.2]⟩

theorem predictions (hc : IncomingDecision) (h : ∀ e, D e → Input e (V e))
    (hn : Nonaccumulation) : Guess.Predictions D V :=
  hc.predictions_of_isolated h (Guess.isolated_predictions graph_re
    (fun e he => compile h e he.1) (fun _ he => he.2) hn)

/-- No degree bound is supplied with a polynomial germ. -/
theorem polynomial_predictions (hc : IncomingDecision) (h : ∀ e, D e → Input e (V e))
    (hp : ∀ e, D e → Guess.PolynomialAtZero (V e)) (u : Hilbert16.ODE.Uniform) :
    Guess.Predictions D V :=
  hc.predictions_of_isolated h (Guess.polynomial_isolated u graph_re
    (fun e he => compile h e he.1) (fun _ he => he.2) (fun e he => hp e he.1))

end IncomingDecision
end Plane.Chain
