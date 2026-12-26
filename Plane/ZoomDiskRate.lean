import Plane.ScoreDecay

/-! # A uniform radial contraction rate on the unit disk -/
noncomputable section
namespace Plane.Escape.Zoom
open Real

/-- On the unit interval the second term in the brake dominates
the square of the correction in its first term. -/
theorem half_le_brake {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    1/2 ≤ brake s := by
  have hs : s^2 ≤ 1 := pow_le_one₀ h₀ h₁
  have hh : (s^2 * sin s^4)^2 ≤ 2 * s^2 * sin s^8 := by
    rw [mul_pow,show (sin s^4)^2 = sin s^8 by ring]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg s] : (s^2)^2 ≤ 2*s^2) (by positivity)
  rw [brake]
  exact le_trans (by nlinarith [sq_nonneg (s^2 * sin s^4 - 1/2)])
    (add_le_add_right hh ((1 - s^2 * sin s^4)^2))

theorem disk_rate {h x y : ℝ} (hh : 0 ≤ h) (M : ℕ) (hs : x^2 + y^2 ≤ 1) :
    rate M h x y 0 ≤ -((1/2:ℝ)^M) ∧ rate M h x y 1 ≤ -((1/2:ℝ)^M) := by
  have hy : |y| ≤ 1 := by nlinarith [sq_abs y,sq_nonneg x]
  have hb := neg_le_neg (pow_le_pow_left₀ (by norm_num) (half_le_brake (by positivity) hs) M)
  exact ⟨(rate_x_bound hh M (A_neg_of_low_height hh hy x).le).trans hb,
    (rate_y_bound hh M x y).trans hb⟩

end Plane.Escape.Zoom
