import Plane.ApproxSpin
import Plane.ApproxAngular
import Plane.SampleGate

/-! # Computing derivative tables for both choices of radial sign -/
noncomputable section
namespace Plane.Gate
open Approx Euler.Net
open Escape (coords)

variable {U : ℕ → ℕ → Prop} {H : Escape.Formula} (h : BandScore U H)
include h

theorem coeff_bounds : Bounds (fun e p => Cutoff.coeff (H e) (coords.symm p)) := by
  simp_rw [Gate.split]
  exact wave_bounds.add (angular_bounds h)

theorem field_uniform {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (j : Fin 2) :
    Uniform (fun e p => coords (Cutoff.field σ (H e) (coords.symm p)) j) := by
  apply tabulate _ (field_evaluates h hσ j)
  have hb : Bounds (fun e p => σ * Cutoff.coeff (H e) (coords.symm p)) := by
    rcases hσ with rfl|rfl
    · simpa using coeff_bounds h
    simpa using (coeff_bounds h).neg
  exact hb.rotate j

end Plane.Gate
