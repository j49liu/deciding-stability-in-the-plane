import Plane.PoleDecideData
import Plane.PoleDecideOrbitDecision
import Plane.PoleRaysUniversal

/-! # Combining equilibrium uniqueness and the two pole tests -/
namespace Plane.Evolution.PolynomialChart.Rational
open Rates Search

private theorem guarded {D P : ℕ → Prop} (h : ComputablePred D) (hp : DecidesOn D P) :
    ComputablePred (fun e => D e ∧ P e) := by
  obtain ⟨k,hk,he⟩ := hp
  obtain ⟨d,hd⟩ := h
  let _ : DecidablePred D := d
  have ht := Partrec.cond hd hk (Computable.const (0:ℕ)).partrec
  apply (bit_computable _).mp
  apply ht.of_eq_tot
  intro e
  by_cases hm : D e
  · by_cases hu : P e <;> simpa [bit,hm,hu] using he e hm
  · simp [bit,hm]

/-- The pole searches are run only after the uniqueness test succeeds.
Hence their behavior on fields with other equilibria is immaterial. -/
theorem admissible_of_unique (h : ComputablePred (fun e => Unique (degree e) (coeff e))) :
    ComputablePred admissible := by
  obtain ⟨g,hg,hf⟩ := field_data
  obtain ⟨r,hr,hi⟩ := infinity_data
  exact guarded h (pole_decide (d := degree) (C := coeff) hg hr hf hi)

end Plane.Evolution.PolynomialChart.Rational
