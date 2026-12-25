import Plane.Patch

/-! # Bounds for a product of three double exponentials -/
noncomputable section
namespace Plane.Patch
open Tame Pole Metric Gevrey

variable {D : Set ℂ} {U : ℂ → ℝ} {f : Space → ℂ}

def DiskBound (D : Set ℂ) (U : ℂ → ℝ) (f : Space → ℂ) (n : ℕ) :=
  ∀ x ∈ D, ∀ w ∈ ball (embed x) ((U x ^ n)⁻¹),
    AnalyticAt ℂ f w ∧ ‖f w - f (embed x)‖ ≤ 1/4 ∧ ‖f w‖ ≤ U x ^ n

theorem disk (hu : ∀ x ∈ D, 2 ≤ U x) (hf : Good D U embed f) :
    ∃ m : ℕ, ∀ k, m ≤ k → DiskBound D U f k := by
  obtain ⟨m,hm⟩ := hf
  refine ⟨m+2,fun k hk x hx w hw => ?_⟩
  have h := hu x hx
  have h1 : 1 ≤ U x := by linarith
  have hp : 0 < U x := by linarith
  rw [mem_ball,dist_eq_norm] at hw
  have h4 : 4 * U x ^ m ≤ U x ^ k := by
    refine le_trans ?_ (pow_le_pow_right₀ h1 hk)
    rw [pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hm' := hm x hx
  obtain ⟨ha,hb⟩ := hm'.2 w (hw.trans_le (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ h1 (by omega))))
  have hs : ‖f w - f (embed x)‖ ≤ 1/4 := by
    refine hb.trans ((mul_le_mul_of_nonneg_left hw.le (by positivity)).trans ?_)
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨ha,hs,?_⟩
  have hone : 1 ≤ U x ^ m := one_le_pow₀ h1
  linarith [norm_le_norm_sub_add (f w) (f (embed x)),hm'.1]

def cut (w : ℂ) := Complex.exp (-Complex.exp w)

theorem cut_control {u : ℝ} {w : ℂ} (hw : ‖w - (u:ℂ)‖ ≤ 1/4) :
    ‖cut w‖ ≤ Real.exp (-(1/4) * Real.exp (u-1/4)) := by
  have hr := (Complex.abs_re_le_norm _).trans hw
  have hi := (Complex.abs_im_le_norm _).trans hw
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hr hi
  have hh : u-1/4 ≤ w.re := by linarith [(abs_le.mp hr).1]
  have hc : 1/4 ≤ Real.cos w.im := by
    nlinarith [show 1-w.im^2/2 ≤ Real.cos w.im from Real.one_sub_sq_div_two_le_cos,
      sq_abs w.im,abs_nonneg w.im]
  rw [cut,Complex.norm_exp,Complex.neg_re,Complex.exp_re,Real.exp_le_exp]
  linarith [mul_le_mul (Real.exp_le_exp.mpr hh) hc (by norm_num) (Real.exp_pos _).le]

theorem product_control {a b c u r : ℝ} (hr : 2 ≤ r) (hu : u = r * (2+a+b+c))
    (hc : 1 ≤ c) {x y z : ℂ} (hx : ‖x - (a:ℂ)‖ ≤ 1/4)
    (hy : ‖y - (b:ℂ)‖ ≤ 1/4) (hz : ‖z - (c:ℂ)‖ ≤ 1/4) :
    ‖cut x * cut y * cut z‖ ≤ damping (1/(8*r)) u := by
  let m := max a (max b c)
  have hm1 : a ≤ m := le_max_left _ _
  have hm2 : b ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm3 : c ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hp : 0 < r := by linarith
  have h₁ : 1/(8*r)*u ≤ m-1/4 := by rw [hu]; field_simp; nlinarith
  have h₂ : 1/(8*r) ≤ 1/4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hb : Real.exp (m-1/4) ≤ Real.exp (a-1/4)+Real.exp (b-1/4)+Real.exp (c-1/4) := by
    rcases le_total a (max b c) with h|h
    · rw [show m = max b c from max_eq_right h]
      rcases le_total b c with h'|h'
      · rw [max_eq_right h']; linarith [Real.exp_pos (a-1/4),Real.exp_pos (b-1/4)]
      · rw [max_eq_left h']; linarith [Real.exp_pos (a-1/4),Real.exp_pos (c-1/4)]
    · rw [show m = a from max_eq_left h]; linarith [Real.exp_pos (b-1/4),Real.exp_pos (c-1/4)]
  rw [norm_mul,norm_mul]
  refine le_trans (mul_le_mul
    (mul_le_mul (cut_control hx) (cut_control hy) (norm_nonneg _) (Real.exp_pos _).le)
    (cut_control hz) (norm_nonneg _) (by positivity)) ?_
  rw [← Real.exp_add,← Real.exp_add,damping,Real.exp_le_exp]
  linarith [mul_le_mul h₂ ((Real.exp_le_exp.mpr h₁).trans hb)
    (Real.exp_pos _).le (by norm_num)]

end Plane.Patch
