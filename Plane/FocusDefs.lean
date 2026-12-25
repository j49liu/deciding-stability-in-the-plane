import Plane.ReturnEvents

/-! # Cartesian formula for the smooth focus -/

noncomputable section
namespace Plane.Return.Focus

def T (z : ℂ) := 1 / ‖z‖^2
def arg (z : ℂ) := T z ^ 2 * (z.re^2 - z.im^2)
def term (R : ℝ → ℝ) (z : ℂ) :=
  if z = 0 then 0 else Real.exp (T z * (R (arg z) - 4))
def coeff (R : Bool → ℝ → ℝ) := term (R false) - term (R true)
def field (R : Bool → ℝ → ℝ) (z : ℂ) := ((coeff R z : ℂ) + Complex.I) * z

theorem sole (R : Bool → ℝ → ℝ) (z : ℂ) : field R z = 0 ↔ z = 0 := by
  have hn : (coeff R z : ℂ) + Complex.I ≠ 0 := fun h => by
    simpa using congrArg Complex.im h
  simp only [field,mul_eq_zero,hn,false_or]

theorem regular {R : Bool → ℝ → ℝ} {n : WithTop ℕ∞} (h : ContDiff ℝ n (coeff R)) :
    ContDiff ℝ n (field R) :=
  ((Complex.ofRealCLM.contDiff.comp h).add contDiff_const).mul contDiff_id

theorem coeff_bound {R : Bool → ℝ → ℝ} (hr : ∀ i x, R i x ≤ 1) (z : ℂ) :
    |coeff R z| ≤ 2 := by
  have hh (i : Bool) : |term (R i) z| ≤ 1 := by
    unfold term
    split
    · simp
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (by unfold T; positivity) (by linarith [hr i (arg z)])
  exact (abs_sub _ _).trans (by linarith [hh true,hh false])

end Plane.Return.Focus
