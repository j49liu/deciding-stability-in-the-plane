import Plane.Zoom
import Plane.ZoomDiskRate

/-! # A common inward bound for all dilations after inversion -/
noncomputable section
namespace Plane.Escape.Zoom
open Evolution Real

variable {H : Formula} {M : ℕ}

private theorem disk_chart (d e : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    chart d e z 0 ^ 2 + chart d e z 1 ^ 2 ≤ 1 := by
  have h₁ : (size d e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_size _ _)
  have h₂ : 0 < (size d e)⁻¹ := inv_pos.mpr (size_pos _ _)
  change ((size d e)⁻¹ * z.re)^2 + ((size d e)⁻¹ * z.im)^2 ≤ 1
  have h : z.re^2 + z.im^2 = ‖z‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  rw [mul_pow,mul_pow,← mul_add,h]
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h₂.le h₁)).trans
    (pow_le_one₀ (norm_nonneg _) hz)

private theorem disk_coord (H : Formula) (M d e : ℕ) (z : ℂ) (i : Fin 2) :
    coords (raw H M d e z) i =
      component (chart d e) M H e i z * coords z i := by
  have hne := (size_pos d e).ne'
  rw [raw,symm_apply,map_smul,coords.apply_symm_apply,Pi.smul_apply,smul_eq_mul,field]
  change size d e * (component (chart d e) M H e i z * ((size d e)⁻¹ * coords z i)) = _
  field_simp

theorem raw_disk (h : EscapeFamily H M) (d e : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    inner ℝ z (raw H M d e z) ≤ -((1/2:ℝ)^M) * ‖z‖^2 := by
  obtain ⟨h₀,h₁⟩ := disk_rate (h.score.nonneg e _ _) M (disk_chart d e z hz)
  rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  change coords (raw H M d e z) 0 * z.re - coords (raw H M d e z) 1 * -z.im ≤ _
  rw [disk_coord,disk_coord,mul_neg,sub_neg_eq_add,Complex.sq_norm,Complex.normSq_apply,
    mul_add]
  change component (chart d e) M H e 0 z * z.re * z.re +
    component (chart d e) M H e 1 z * z.im * z.im ≤ _
  rw [mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right h₀ (mul_self_nonneg _))
    (mul_le_mul_of_nonneg_right h₁ (mul_self_nonneg _))

theorem source_disk (h : EscapeFamily H M) (d e : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    inner ℝ z (source H M d e z) ≤ -exp (1 - exp 1) * ‖z‖^2 := by
  have hm : exp (1 - exp 1) ≤ brakeSpeed z :=
    exp_le_exp.mpr (sub_le_sub_left (exp_le_exp.mpr (pow_le_one₀ (norm_nonneg _) hz)) _)
  have hp := (exp_pos _).le.trans hm
  rw [source_eq,smul_comm,real_inner_smul_right,real_inner_smul_right]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (raw_disk h d e z hz)
    (by positivity : 0 ≤ (2:ℝ)^M)) hp).trans ?_
  rw [← mul_assoc ((2:ℝ)^M),mul_neg,← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,
    one_pow,← mul_assoc,mul_neg,mul_one]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hm) (sq_nonneg _)

theorem inward (h : EscapeFamily H M) (d e : ℕ) (w : ℂ) (hw : 1 ≤ ‖w‖) :
    inner ℝ w (family H M d e w) ≤ -exp (1 - exp 1) * ‖w‖^2 :=
  invField_inward (source_disk h d e) hw

end Plane.Escape.Zoom
