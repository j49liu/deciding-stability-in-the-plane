import Plane.PoleGevrey

/-! # A spatial dilation before slowing the field and inverting -/
noncomputable section
namespace Plane.Escape.Zoom
open Evolution

def size (d e : ℕ) : ℝ := (1+(e:ℝ))^d

theorem size_pos (d e : ℕ) : 0 < size d e := by unfold size; positivity

theorem one_le_size (d e : ℕ) : 1 ≤ size d e := one_le_pow₀ (by simp)

def chart (d e : ℕ) : ℂ ≃L[ℝ] Pt where
  toFun z := (size d e)⁻¹ • coords z
  invFun x := size d e • coords.symm x
  left_inv z := by simp only [map_smul,coords.symm_apply_apply,smul_inv_smul₀ (size_pos d e).ne']
  right_inv x := by simp only [map_smul,coords.apply_symm_apply,inv_smul_smul₀ (size_pos d e).ne']
  map_add' x y := by simp [smul_add]
  map_smul' t z := by
    change (size d e)⁻¹ • coords (t • z) = t • (size d e)⁻¹ • coords z
    rw [map_smul,smul_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem chart_apply (d e : ℕ) (z : ℂ) : chart d e z = (size d e)⁻¹ • coords z := rfl

theorem symm_apply (d e : ℕ) (x : Pt) : (chart d e).symm x = size d e • coords.symm x := rfl

def raw (H : Formula) (M d e : ℕ) (z : ℂ) := (chart d e).symm (field M H e (chart d e z))
/-- The constant clock multiplier compensates for the auxiliary trigonometric brake. -/
def speed (M : ℕ) (z : ℂ) := (2:ℝ)^M * brakeSpeed z

def source (H : Formula) (M d e : ℕ) := scaled (chart d e) (speed M) M H e

theorem source_eq (H : Formula) (M d e : ℕ) (z : ℂ) :
    source H M d e z = (2:ℝ)^M • (brakeSpeed z • raw H M d e z) := by
  rw [smul_smul]
  rfl

def family (H : Formula) (M d e : ℕ) := invField (source H M d e)

end Plane.Escape.Zoom
