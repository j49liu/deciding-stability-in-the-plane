import Plane.CircuitSections

/-! # Vertical and horizontal ends of the line of directions -/
noncomputable section
namespace Plane.Foliate.Circuit
open Filter Topology Set BlowupJet
variable {α : Type*} {C : Labels α} {L : ℂ → ℝ} {i j b : Bool} {k : α}

theorem horizontal {t : ℝ} (ht : 0 < sign i*t) :
    Y C (pull L false 0) (retained i j false i) t = Y C L j t := by
  refine Eq.trans ?_ (C.scale (fun y => L ⟨t,sign j*y⟩) ht)
  apply congrArg C.tag
  funext x
  apply congrArg L
  apply Complex.ext
  · rfl
  change t * (sign (xor j i)*x+0) = sign j * (sign i*t*x)
  rw [retained_sign,slope]
  ring

theorem vertical {t : ℝ} (ht : 0 < sign j*t) :
    Y C (pull L true 0) (retained i j true j) t = X C L i t := by
  refine Eq.trans ?_ (C.scale (fun y => L ⟨sign i*y,t⟩) ht)
  apply congrArg C.tag
  funext x
  apply congrArg L
  apply Complex.ext
  · change t * (sign (xor i j)*x+0) = sign i * (sign j*t*x)
    rw [retained_sign,slope]
    ring
  rfl

theorem reciprocal (C : Labels α) (L : ℂ → ℝ) (i j : Bool) {t : ℝ} (ht : 0 < t) :
    X C (pull L true 0) j (slope i j*t⁻¹) = fan C L i j t := by
  refine Eq.trans (C.scale (fun y => pull L true 0 ⟨sign j*y,slope i j*t⁻¹⟩) ht).symm ?_
  apply congrArg C.tag
  funext x
  apply congrArg L
  apply Complex.ext
  · change sign j*(t*x)*(slope i j*t⁻¹+0) = sign i*x
    rw [slope,add_zero]
    have hs : sign j * sign j = 1 := by cases j <;> simp [sign]
    field_simp
    linear_combination sign i * x * hs
  rfl

theorem fan_left (h : Slab C (pull L false 0) b i (retained i j false i) k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), fan C L i j t = k := by
  filter_upwards [self_mem_nhdsWithin,(pos_scale (slope_ne i j)).eventually h.1] with t ht hu
  have hs : sign (retained i j false i) = slope i j := by
    rw [show retained i j false i = xor j i from rfl,retained_sign,slope,slope,mul_comm]
  have he := fan_eq C L i j 0 t
  rw [mul_zero,sub_zero] at he
  rw [← he]
  apply hu
  intro _
  rw [← hs]
  exact scale_pos _ ht

theorem fan_right (h : Slab C (pull L true 0) true j (retained i j true j) k) :
    ∀ᶠ t in atTop, fan C L i j t = k := by
  filter_upwards [eventually_gt_atTop 0,tendsto_inv_atTop_nhdsGT_zero.eventually
    ((pos_scale (slope_ne i j)).eventually h.1)] with t ht hu
  rw [← reciprocal C L i j ht]
  apply hu
  intro _
  rw [← retained_sign]
  exact scale_pos _ (inv_pos.mpr ht)

end Plane.Foliate.Circuit
