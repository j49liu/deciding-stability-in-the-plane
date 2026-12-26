import Plane.BlowupJet

/-! # Derivative, determinant, and adjugate in the two blow-up charts -/
noncomputable section
namespace Plane.BlowupJet
open Euler.Net Matrix

def jac (s : Bool) (c : ℝ) (z : Pt) : Matrix (Fin 2) (Fin 2) ℝ :=
  if s then !![z 1+c,z 0;1,0] else !![1,0;z 1+c,z 0]

theorem jac_det (s : Bool) (c : ℝ) (z : Pt) :
    (jac s c z).det = sign s * z 0 := by
  cases s <;> simp [jac,Matrix.det_fin_two,sign]

theorem jac_adj (s : Bool) (c : ℝ) (z y : Pt) :
    (jac s c z).adjugate.mulVec y = adj s c z y := by
  funext i
  cases s <;> fin_cases i <;>
    simp [jac,Matrix.adjugate_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
      adj,first,second,sign] <;> ring

theorem chart_deriv (s : Bool) (c : ℝ) (z : Pt) :
    HasFDerivAt (chart s c) (jac s c z).mulVecLin.toContinuousLinearMap z := by
  have h₀ := hasFDerivAt_apply (𝕜 := ℝ) 0 z
  have h₁ := h₀.mul ((hasFDerivAt_apply (𝕜 := ℝ) 1 z).add_const c)
  apply hasFDerivAt_pi''
  intro i
  cases s <;> fin_cases i
  · convert! h₀ using 1
    ext v
    simp [jac,dotProduct,Fin.sum_univ_two]
  · convert! h₁ using 1
    ext v
    simp [jac,dotProduct,Fin.sum_univ_two]
    ring
  · convert! h₁ using 1
    ext v
    simp [jac,dotProduct,Fin.sum_univ_two]
    ring
  · convert! h₀ using 1
    ext v
    simp [jac,dotProduct,Fin.sum_univ_two]

theorem fderiv_adj (s : Bool) (c : ℝ) (z y : Pt) :
    fderiv ℝ (chart s c) z (adj s c z y) = (sign s * z 0) • y := by
  rw [(chart_deriv _ _ _).fderiv,← jac_adj]
  change (jac s c z).mulVec _ = _
  rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,jac_det]

end Plane.BlowupJet
