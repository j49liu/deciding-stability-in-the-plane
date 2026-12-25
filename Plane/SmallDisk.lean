import Plane.JetProgram
import Plane.FlowFlat

/-! # Analytic estimates in a punctured neighborhood
For a scalar variable x we use T = x⁻². Later x is the squared
radius of the planar point. The small complex disk is chosen so
that T moves by at most one quarter, including in the imaginary direction.
-/
noncomputable section
namespace Plane.Punctured
open Filter Topology Metric Interpolation
open scoped ContDiff

def U (x : ℝ) := 1+(‖x‖⁻¹)^2
def rad (x : ℝ) := (64*U x^2)⁻¹

theorem u_pos (x : ℝ) : 0 < U x := by unfold U; positivity
theorem r_pos (x : ℝ) : 0 < rad x := by have := u_pos x; unfold rad; positivity

theorem r_small {x : ℝ} (hx : x ≠ 0) : rad x ≤ ‖x‖^4/64 := by
  have hp := norm_pos_iff.mpr hx
  have he : ‖x‖^4/64 = (64 * ((‖x‖⁻¹)^2)^2)⁻¹ := by field_simp
  rw [he,rad]
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  unfold U
  linarith

theorem disk {x : ℝ} (hx : x ≠ 0) (hb : ‖x‖ < 1) {z : ℂ}
    (hz : ‖z-(x:ℂ)‖ ≤ rad x) :
    z ≠ 0 ∧ ‖(z⁻¹)^2 - ((U x-1:ℝ):ℂ)‖ ≤ 1/4 := by
  have hp := norm_pos_iff.mpr hx
  have ht : rad x ≤ ‖x‖/2 := by
    have ha : ‖x‖^4 ≤ ‖x‖^1 := pow_le_pow_of_le_one hp.le hb.le (by norm_num)
    rw [pow_one] at ha
    linarith [r_small hx]
  have hd : ‖(x:ℂ)‖ = ‖x‖ := Complex.norm_real _
  have hl : ‖x‖/2 ≤ ‖z‖ := by linarith [abs_le.mp (abs_norm_sub_norm_le z (x:ℂ)) |>.1]
  have hh : ‖z‖ ≤ 2*‖x‖ := by linarith [abs_le.mp (abs_norm_sub_norm_le z (x:ℂ)) |>.2]
  have hn := norm_pos_iff.mp (show 0 < ‖z‖ by linarith)
  have hxx : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  have he : ((U x-1:ℝ):ℂ) = ((x:ℂ)⁻¹)^2 := by
    simp [U,Real.norm_eq_abs,inv_pow,sq_abs]
  have hid : (z⁻¹)^2 - ((x:ℂ)⁻¹)^2 =
      ((x-z)*(x+z)) / (z^2 * (x:ℂ)^2) := by field_simp; ring
  refine ⟨hn,?_⟩
  rw [he,hid,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,hd,norm_sub_rev]
  have ha : ‖(x:ℂ)+z‖ ≤ 3*‖x‖ := by linarith [norm_add_le (x:ℂ) z]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (‖x‖^4/64) * (3*‖x‖) := by gcongr; exact hz.trans (r_small hx)
    _ ≤ 1/4 * ((‖x‖/2)^2 * ‖x‖^2) := by
      nlinarith [mul_le_mul_of_nonneg_right hb.le (by positivity : 0 ≤ ‖x‖^4),pow_pos hp 4]
    _ ≤ _ := by gcongr

theorem real_derivative {f : ℂ → ℂ} {x : ℝ} (h : AnalyticAt ℂ f x) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => (f t).re) x = (iteratedDeriv n f x).re := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have ha (m : ℕ) : AnalyticAt ℂ (iteratedDeriv m f) x := by
      induction m with
      | zero => simpa using h
      | succ m hm => rw [iteratedDeriv_succ]; exact hm.deriv
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have hd := (ha n).differentiableAt.hasDerivAt.real_of_complex
    have he : iteratedDeriv n (fun t : ℝ => (f t).re) =ᶠ[𝓝 x]
        fun t : ℝ => (iteratedDeriv n f t).re :=
      ((Complex.continuous_ofReal.tendsto x).eventually h.eventually_analyticAt).mono
        fun _ hy => ih hy
    exact (hd.congr_of_eventuallyEq he).deriv

end Plane.Punctured
