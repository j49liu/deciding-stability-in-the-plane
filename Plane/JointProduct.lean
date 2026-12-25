import Plane.JointTime

/-! # Removing the angular denominator by changing the speed -/
noncomputable section
namespace Plane.Joint
open Real

def numerator (h r t : ℝ) (z v : ℂ) :=
  (h : ℂ) * ((h : ℂ)^2 * v - r*z) + (r+(h : ℂ)^2) * t * Complex.I * z

theorem cancel (h s : ℝ) (z v : ℂ) :
    let a := (1 + exp (4*s)*h^2)⁻¹
    (exp (-4*s) + h^2) •
      ((h : ℂ) * (((1-a:ℝ) : ℂ)*v - a*z) + exp (-8*s)*Complex.I*z) =
      numerator h (exp (-4*s)) (exp (-8*s)) z v := by
  intro a
  have hp : 0 < 1 + exp (4*s)*h^2 := by positivity
  have he : (exp (-4*s) + h^2) * a = exp (-4*s) := by
    rw [neg_mul,Real.exp_neg]
    unfold a
    field_simp
  have hc := congrArg Complex.ofReal he
  rw [Complex.real_smul,numerator]
  simp only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_one] at hc ⊢
  linear_combination (-(h:ℂ)*(v+z)) * hc

theorem product (K : ℝ → ℝ) (G : ℂ → ℂ) (z : ℂ) :
    let s := ‖z‖^2
    rescaled K G z = (exp (-s) : ℝ) • ((exp (-s^2 + s) : ℝ) •
      numerator (K s - 1) (exp (-4*s)) (exp (-8*s)) z (G z)) := by
  intro s
  rw [smul_smul,← Real.exp_add,show -s+(-s^2+s) = -s^2 by ring]
  simp only [rescaled,combined,← mul_smul_comm]
  rw [cancel,Complex.real_smul]

end Plane.Joint
