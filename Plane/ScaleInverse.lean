import Plane.FlowDerivative

/-!
# The inverted vector field has zero Taylor series

The factor from the derivative of inversion acts on the pulled-back
field by a quadratic polynomial in the new variable. Every term of the
Leibniz rule therefore contains a vanishing derivative.
-/

namespace Plane.Evolution
open scoped ContDiff

theorem invField_flat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : E → E} (h : ContDiff ℝ ∞ (X ∘ invPoint) ∧
      ∀ n, iteratedFDeriv ℝ n (X ∘ invPoint) 0 = 0) :
    ContDiff ℝ ∞ (invField X) ∧ ∀ n, iteratedFDeriv ℝ n (invField X) 0 = 0 := by
  let G := X ∘ invPoint
  let a (w : E) := inner ℝ w (G w)
  let b (w : E) := 2*a w
  let U (w : E) := b w • w
  let V (w : E) := ‖w‖^2 • G w
  have hi : ContDiff ℝ ∞ (id : E → E) := contDiff_id
  have hc : ContDiff ℝ ∞ (fun _ : E => (2:ℝ)) := contDiff_const
  have hn : ContDiff ℝ ∞ (fun w : E => ‖w‖^2) := contDiff_norm_sq ℝ
  have ha : ContDiff ℝ ∞ a := hi.inner ℝ h.1
  have hb : ContDiff ℝ ∞ b := hc.mul ha
  have hu : ContDiff ℝ ∞ U := hb.smul hi
  have hv : ContDiff ℝ ∞ V := hn.smul h.1
  have hj (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hz (n : ℕ) : iteratedFDeriv ℝ n a 0 = 0 := by
    have h₁ := (innerSL ℝ (E := E)).norm_iteratedFDeriv_le_of_bilinear hi h.1 0 (hj n)
    simp only [h.2,norm_zero,mul_zero,Finset.sum_const_zero] at h₁
    exact norm_eq_zero.mp (le_antisymm h₁ (norm_nonneg _))
  have hz' (n : ℕ) : iteratedFDeriv ℝ n b 0 = 0 := by
    have h₁ := norm_iteratedFDeriv_mul_le hc ha 0 (hj n)
    simp only [hz,norm_zero,mul_zero,Finset.sum_const_zero] at h₁
    exact norm_eq_zero.mp (le_antisymm h₁ (norm_nonneg _))
  change ContDiff ℝ ∞ (U - V) ∧ ∀ n, iteratedFDeriv ℝ n (U - V) 0 = 0
  refine ⟨hu.sub hv,fun n => ?_⟩
  have hU : iteratedFDeriv ℝ n U 0 = 0 := by
    have h₁ := norm_iteratedFDeriv_smul_le hb hi 0 (hj n)
    simp only [hz',norm_zero,mul_zero,zero_mul,Finset.sum_const_zero] at h₁
    exact norm_eq_zero.mp (le_antisymm h₁ (norm_nonneg _))
  have hV : iteratedFDeriv ℝ n V 0 = 0 := by
    have h₁ := norm_iteratedFDeriv_smul_le hn h.1 0 (hj n)
    simp only [h.2,norm_zero,mul_zero,Finset.sum_const_zero] at h₁
    exact norm_eq_zero.mp (le_antisymm h₁ (norm_nonneg _))
  rw [iteratedFDeriv_sub (hu.of_le (hj n)) (hv.of_le (hj n)),Pi.sub_apply,hU,hV,sub_zero]

end Plane.Evolution
