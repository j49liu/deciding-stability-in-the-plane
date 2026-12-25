import Mathlib

/-!
# Exponential factors in the joint field

On a half-line bounded above, every derivative of the exponential
has the same constant bound. Composition preserves temperate growth
when the inner function takes values in that half-line.
-/

namespace Plane.Joint
open Function Set Real
open scoped ContDiff

theorem exp_growth_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : HasTemperateGrowth f) {b : ℝ} (hb : ∀ x, f x ≤ b) :
    HasTemperateGrowth (fun x => exp (f x)) := by
  have hr : range f ⊆ Iic b := by rintro _ ⟨x,rfl⟩; exact hb x
  refine HasTemperateGrowth.comp' (g := Real.exp) (f := f) hr (uniqueDiffOn_Iic b) contDiff_exp.contDiffOn ?_ hf
  intro N
  refine ⟨0,exp b,(exp_pos _).le,fun n _ x hx => ?_⟩
  rw [pow_zero,mul_one,norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic b)
      (contDiff_exp (n := n)).contDiffAt hx,
    iteratedDeriv_eq_iterate,iter_deriv_exp,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr hx

theorem quartic_growth :
    HasTemperateGrowth (fun z : ℂ => exp (- (‖z‖^2)^2 + ‖z‖^2)) := by
  have h := hasTemperateGrowth_norm_sq ℂ
  exact exp_growth_of_le ((h.pow 2).neg.add h) (b := 1) fun z => by
    nlinarith [sq_nonneg (‖z‖^2-1)]

theorem exp_growth (a : ℝ) (ha : 0 ≤ a) :
    HasTemperateGrowth (fun z : ℂ => exp (-a * ‖z‖^2)) :=
  exp_growth_of_le ((HasTemperateGrowth.const (-a)).mul (hasTemperateGrowth_norm_sq ℂ))
    (b := 0) (fun _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _))

end Plane.Joint
