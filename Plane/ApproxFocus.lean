import Plane.ApproxExp
import Plane.ApproxSpin
import Plane.SampleFocus
import Plane.PredictionResult

/-! # The elementary focus reduction with uniform derivative names -/
noncomputable section
namespace Plane.Return.Focus
open Approx Euler.Net Filter
open Escape (coords)
open scoped ContDiff

theorem radius_eq (p : Pt) : T (coords.symm p) = t p := by
  rw [T,coords_norm_sq,one_div,t]

theorem argument_tube : Tube D radial (fun _ p => arg (coords.symm p)) := by
  simp only [arg,radius_eq]
  exact (reciprocal.pow weight 2).mul weight
    (((Tube.coord weight 0).pow weight 2).sub weight ((Tube.coord weight 1).pow weight 2))

section
variable {S H : ℕ → Bool → ℝ → ℝ}
  (hS : ∀ i, Sine (fun e (z : Pt) => S e i (z 0)))
  (hH : ∀ i, Sine (fun e (z : Pt) => H e i (z 0)))
  (hs : ∀ e i x, 0 ≤ S e i x ∧ 0 ≤ H e i x)
include hS hH hs

theorem term_bounds (i : Bool) :
    Bounds (fun e p => term (score (S e) (H e) i) (coords.symm p)) := by
  have h₁ := argument_tube.sine weight (hS i)
  have h₂ := argument_tube.sine weight (hH i)
  have hb := ((Tube.const weight 1).add weight h₁).inv weight (by
    refine ⟨0,fun c hc => ?_⟩
    rw [pow_zero,inv_one]
    exact le_trans (le_add_of_nonneg_right (hs _ _ _).1) (le_abs_self _))
  have hd : Tube D radial (fun e p => t p * (score (S e) (H e) i (arg (coords.symm p)) - 4)) := by
    simp only [score,value,div_eq_mul_inv]
    exact reciprocal.mul weight (((h₁.mul weight hb).sub weight h₂).sub weight (Tube.const weight 4))
  have hr (e : ℕ) := (rapid_term hS hH hs e i).smooth
  apply exp_bounds hd
  · exact fun e => (hr e).1.comp coords.symm.contDiff
  · intro e n
    exact pull_flat (hr e).1 0 (by rw [map_zero]; exact (hr e).2) n
  · intro e p
    have ht : 0 ≤ t p := by unfold t; positivity
    have hv : score (S e) (H e) i (arg (coords.symm p)) ≤ 1 :=
      (sub_le_self _ (hs _ _ _).2).trans (value_lt_one (hs _ _ _).1).le
    nlinarith
  · intro e p hp
    simp [term,hp,radius_eq]

theorem field_bounds (j : Fin 2) :
    Bounds (fun e p => coords (field (score (S e) (H e)) (coords.symm p)) j) := by
  have hc : Bounds (fun e p => coeff (score (S e) (H e)) (coords.symm p)) :=
    (term_bounds hS hH hs false).sub (term_bounds hS hH hs true)
  exact hc.rotate j

theorem field_uniform (j : Fin 2) :
    Uniform (fun e p => coords (field (score (S e) (H e)) (coords.symm p)) j) :=
  tabulate (field_bounds hS hH hs j) (field_evaluates hS hH hs j)

end
end Plane.Return.Focus
