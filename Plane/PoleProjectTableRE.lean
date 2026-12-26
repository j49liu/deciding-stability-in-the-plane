import Plane.PoleProjectTable
import Plane.ProbeEither

/-!
# Lifting an enumerable test on sparse polynomials to rational fields

The witness for each sector includes a code and a checked polynomial
identity. Different sectors may use different witnesses.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart.Rational
open Euler
open Isolates.Level (Side Code unit)

theorem lift_section_re {P : (ℝ → ℝ → ℝ) → Prop}
    (hp : REPred (fun p : Code => P (Isolates.Level.run p))) (s : Side) :
    REPred (fun e => P (sectionValue e s)) := by
  have ht := both (sectionCode_re s) (Euler.pre hp (Primrec.snd (α := ℕ)))
  apply (enum_exists (P := fun e p => (∀ t u, Isolates.Level.run p t u = sectionValue e s t u) ∧
    P (Isolates.Level.run p)) ht).of_eq
  intro e
  constructor
  · rintro ⟨p,he,hp⟩
    rwa [← show Isolates.Level.run p = sectionValue e s from funext fun t => funext (he t)]
  · intro h
    obtain ⟨p,he⟩ := exists_sectionCode e s
    exact ⟨p,he,by rwa [show Isolates.Level.run p = sectionValue e s from funext fun t => funext (he t)]⟩

theorem unique_re_of_projection
    (hp : REPred (fun p : Code => ∀ t : ℝ, t ≠ 0 → ∀ u ∈ unit, Isolates.Level.run p t u ≠ 0)) :
    REPred (fun e => Unique (degree e) (coeff e)) := by
  have ht := lift_section_re (P := fun f => ∀ t : ℝ, t ≠ 0 → ∀ u ∈ unit, f t u ≠ 0) hp
  apply (both (ht (false,false)) (both (ht (false,true))
    (both (ht (true,false)) (ht (true,true))))).of_eq
  intro e
  rw [unique_iff_sections]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩ ⟨_|_,_|_⟩ <;> assumption
  · exact fun h => ⟨h _,h _,h _,h _⟩

theorem not_unique_re_of_projection
    (hp : REPred (fun p : Code => ∃ t : ℝ, t ≠ 0 ∧ ∃ u ∈ unit, Isolates.Level.run p t u = 0)) :
    REPred (fun e => ¬ Unique (degree e) (coeff e)) := by
  have ht := lift_section_re (P := fun f => ∃ t : ℝ, t ≠ 0 ∧ ∃ u ∈ unit, f t u = 0) hp
  apply (either (ht (false,false)) (either (ht (false,true))
    (either (ht (true,false)) (ht (true,true))))).of_eq
  intro e
  rw [unique_iff_sections]
  push Not
  constructor
  · rintro (h|h|h|h) <;> exact ⟨_,h⟩
  · rintro ⟨⟨_|_,_|_⟩,h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

end Plane.Evolution.PolynomialChart.Rational
