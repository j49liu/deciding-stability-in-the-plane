import Plane.CrossDataBounds
import Plane.CrossDataEval
import Plane.ApproxSpin

/-! # Finite rational derivative tables for the radial crossing fields -/
noncomputable section
namespace Plane.Cross
open Euler.Net Approx
open Escape (coords)
open Return.Focus (Evaluable)

variable {U : ℕ → ℕ → Prop} {H : Height} (h : Classified U H)
include h

theorem outside_uniform (j : Fin 2) :
    Uniform (fun e p => coords (Radial.field (outside H e) (coords.symm p)) j) :=
  tabulate ((outside_bounds h).rotate j) (outside_evaluates h j)

theorem inside_uniform_of_evaluable {σ : ℝ} (hσ : Evaluable (fun _ _ => σ)) (j : Fin 2) :
    Uniform (fun e p => coords (Radial.field (inside H e σ) (coords.symm p)) j) :=
  tabulate ((inside_bounds h σ).rotate j) (inside_evaluates h hσ j)

theorem inside_uniform {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (j : Fin 2) :
    Uniform (fun e p => coords (Radial.field (inside H e σ) (coords.symm p)) j) := by
  have h₁ : Evaluable (fun _ _ => 1) := by simpa using Evaluable.nat 1
  apply inside_uniform_of_evaluable h _ j
  rcases hσ with rfl | rfl
  · exact h₁
  · exact h₁.neg

end Plane.Cross
