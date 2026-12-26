import Plane.PoleDecideOrbit
import Plane.FoliateCharacteristic

/-! # Deciding both pole tests from local Taylor programs -/
noncomputable section
namespace Plane.Evolution.PolynomialChart
open Euler.Net AlgebraicSeries Search

private theorem neither {D P Q R : ℕ → Prop} (hp : DecidesOn D P) (hq : DecidesOn D Q)
    (he : ∀ e, D e → (R e ↔ ¬ P e ∧ ¬ Q e)) : DecidesOn D R := by
  obtain ⟨u,hu,hu'⟩ := hp
  obtain ⟨v,hv,hv'⟩ := hq
  have hc : Computable₂ (fun p : ℕ × ℕ => fun b : ℕ => 1 - (p.2+b)) :=
    (Primrec.nat_sub.comp (.const 1) (Primrec.nat_add.comp (Primrec.snd.comp .fst) .snd)).to_comp
  have hm : Partrec₂ (fun e a => (v e).map (fun b => 1 - (a+b))) :=
    (hv.comp (Computable.fst (β := ℕ))).map hc
  refine ⟨_,hu.bind hm,?_⟩
  intro e hd
  refine Part.mem_bind_iff.mpr ⟨_,hu' e hd,?_⟩
  refine (Part.mem_map_iff _).mpr ⟨_,hv' e hd,?_⟩
  by_cases h₁ : P e <;> by_cases h₂ : Q e <;> simp [Rates.bit,he e hd,h₁,h₂]

variable {g h : Isolates.Graph} {D : ℕ → Prop}
  {d : ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℂ}

/-- The coefficient programs may use different enumerations at the two
poles. No radius or convergence rate is supplied to either decision. -/
theorem pole_decision (hg : Isolates.Enumerable g) (hh : Isolates.Enumerable h)
    (hp : ∀ e, D e → ∃ A, Guess.Untailed g e A (pointField (field (d e) (C e))))
    (hi : ∀ e, D e → ∃ A, Guess.Untailed h e A (pointField (infinity (d e) (forms (C e)))))
    (hu : ∀ e, D e → Unique (d e) (C e)) :
    DecidesOn D (fun e => PoleTests (forward (d e) (C e)) (backward (d e) (C e))) := by
  have ho := Guess.characteristic (V := fun e => field (d e) (C e)) hg hp
    (fun e he => (hu e he).field_isolated)
  have ha := Guess.characteristic (V := fun e => infinity (d e) (forms (C e))) hh hi
    (fun e he => (hu e he).infinity_isolated)
  exact neither ho.1 ha.2 (fun e _ => pole_tests_iff (d e) (C e))

theorem pole_decide (hg : Isolates.Enumerable g) (hh : Isolates.Enumerable h)
    (hp : ∀ e, ∃ A, Guess.Untailed g e A (pointField (field (d e) (C e))))
    (hi : ∀ e, ∃ A, Guess.Untailed h e A (pointField (infinity (d e) (forms (C e))))) :
    DecidesOn (fun e => Unique (d e) (C e))
      (fun e => PoleTests (forward (d e) (C e)) (backward (d e) (C e))) :=
  pole_decision hg hh (fun e _ => hp e) (fun e _ => hi e) (fun _ he => he)

end Plane.Evolution.PolynomialChart
