import Plane.FlowDerivative

/-!
# A direct global Lipschitz estimate for inversion

A trilinear expansion avoids differentiation at the origin and preserves
uniform Lipschitz bounds. The constant 9 is sufficient here.
-/

open EuclideanGeometry

namespace Plane.Evolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : E → E} {K : NNReal}

private noncomputable def A (u v x : E) :=
  (2 * inner ℝ v x) • u - inner ℝ u v • x

private theorem A_le (u v x : E) :
    ‖A u v x‖ ≤ 3 * ‖u‖ * ‖v‖ * ‖x‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2 * (‖v‖ * ‖x‖) * ‖u‖ + ‖u‖ * ‖v‖ * ‖x‖ := by
      gcongr
      · exact abs_real_inner_le_norm _ _
      · exact abs_real_inner_le_norm _ _
    _ = _ := by ring

private theorem invField_expand (X : E → E) (u v : E) :
    invField X u - invField X v =
    A u u (X (invPoint u) - X (invPoint v)) + A u (u-v) (X (invPoint v)) +
      A (u-v) v (X (invPoint v)) := by
  simp only [A,invField,inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq]
  module

private theorem invField_dist (h : LipschitzWith K X) (h0 : X 0 = 0)
    (u v : E) (huv : ‖u‖ ≤ ‖v‖) : dist (invField X u) (invField X v) ≤
    9 * (K : ℝ) * dist u v := by
  by_cases hv : v = 0
  · have hu : u = 0 := norm_le_zero_iff.mp (by simpa [hv] using huv)
    simp [hu,hv]
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hX : ‖X (invPoint v)‖ ≤ K * ‖v‖⁻¹ := by
    simpa [h0] using h.norm_sub_le (invPoint v) 0
  have h1 : ‖A u u (X (invPoint u) - X (invPoint v))‖ ≤
      3 * (K : ℝ) * ‖u-v‖ := by
    refine (A_le _ _ _).trans ?_
    by_cases hu : u = 0
    · simp only [hu, norm_zero, mul_zero, zero_mul]
      positivity
    have hup := norm_pos_iff.mpr hu
    have hdiff := h.dist_le_mul (invPoint u) (invPoint v)
    rw [invPoint,invPoint,dist_inversion_inversion hu hv,dist_zero_right,
      dist_zero_right,dist_eq_norm,dist_eq_norm,one_pow] at hdiff
    calc
      _ ≤ 3 * ‖v‖ * ‖u‖ * (K * (1 / (‖u‖ * ‖v‖) * ‖u-v‖)) := by
        gcongr
        exact hdiff
      _ = _ := by field_simp
  have h2 : ‖A u (u-v) (X (invPoint v))‖ ≤ 3 * (K : ℝ) * ‖u-v‖ := by
    refine (A_le _ _ _).trans ?_
    calc
      _ ≤ 3 * ‖v‖ * ‖u-v‖ * (K * ‖v‖⁻¹) := by gcongr
      _ = _ := by field_simp
  have h3 : ‖A (u-v) v (X (invPoint v))‖ ≤ 3 * (K : ℝ) * ‖u-v‖ := by
    refine (A_le _ _ _).trans ?_
    calc
      _ ≤ 3 * ‖u-v‖ * ‖v‖ * (K * ‖v‖⁻¹) := by gcongr
      _ = _ := by field_simp
  rw [dist_eq_norm,dist_eq_norm,invField_expand]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans ?_
  exact le_of_eq (by ring)

theorem invField_lipschitz (h : LipschitzWith K X) (h0 : X 0 = 0) :
    LipschitzWith (9 * K) (invField X) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_mul, NNReal.coe_ofNat]
  rcases le_total ‖u‖ ‖v‖ with hle | hle
  · exact invField_dist h h0 u v hle
  · rw [dist_comm,dist_comm u]
    exact invField_dist h h0 v u hle

end Plane.Evolution
