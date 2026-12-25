import Plane.JointCriterion

/-! # The differential inequalities in the exterior of the joint construction -/

noncomputable section
namespace Plane.Joint
open Evolution Set Filter Real Topology Escape

def aux (H : Formula) (e : ℕ) (z : ℂ) : ℂ :=
  ⟨z.re*(1+z.im^2)*(-1+z.re^2*A (H e z.re z.im) z.re z.im),
    -z.im * D z.re z.im⟩

def Near (F : ℂ → ℂ) (H : Formula) (e : ℕ) (R : ℝ) : Prop :=
  ∀ z, R ≤ ‖z‖ → ∃ (c : ℝ) (w : ℂ), 0 < c ∧ ‖w‖ ≤ 1/(8*(1+‖z‖^2)) ∧
    F z = c * (aux H e z + w)

variable {U V : ℕ → ℕ → Prop} {K : ℕ → ℝ → ℝ} {H : Formula} {e j : ℕ}
  {F : ℂ → ℂ} {R : ℝ} {f b g : Evolution ℂ}

theorem near_combined (hR : 8 ≤ R) (hk : ∀ s : ℝ, R^2 ≤ s → 2 < K j s) :
    Near (combined (K j) (aux H e)) H e R := by
  intro z hz
  let s := ‖z‖^2
  have hs : 64 ≤ s := by unfold s; nlinarith
  let h := K j s - 1
  have hh : 1 < h := by
    unfold h
    linarith [hk s (by unfold s; nlinarith)]
  let E := exp (4*s)*h^2
  have hE : (1+s)^4 ≤ E := by
    have he : (1+s)^4 ≤ exp (4*s) := by
      rw [show 4*s = (4:ℕ)*s by norm_num, exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp s]) _
    exact he.trans (le_mul_of_one_le_right (exp_pos _).le (by nlinarith))
  have h1 : 1 ≤ E := (one_le_pow₀ (show 1 ≤ 1+s by linarith)).trans hE
  have he : 0 < E := by linarith
  have hhp : 0 < h := by linarith
  let ρ := E⁻¹
  let ε := exp (-8*s)*(1+ρ)/h
  have hr : 0 < ρ := inv_pos.mpr he
  have hρ : ρ ≤ ((1+s)^4)⁻¹ := inv_anti₀ (pow_pos (by linarith) _) hE
  have hε : 0 < ε := by unfold ε; positivity
  have hd : ε ≤ ((1+s)^4)⁻¹ * 2 := by
    have h₁ : exp (-8*s) ≤ ((1+s)^4)⁻¹ := by
      rw [neg_mul,exp_neg]
      apply inv_anti₀
      · exact pow_pos (by linarith) _
      rw [show 8*s = 4*s+4*s by ring,exp_add]
      have ht : (1+s)^4 ≤ exp (4*s) := by
        rw [show 4*s = (4:ℕ)*s by norm_num, exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp s]) _
      nlinarith [show 1 ≤ exp (4*s) by linarith [add_one_le_exp (4*s)]]
    apply le_trans (div_le_self (show 0 ≤ exp (-8*s)*(1+ρ) by positivity) hh.le)
    exact mul_le_mul h₁ (by linarith [show ρ ≤ 1 from inv_le_one_of_one_le₀ h1])
      (by positivity) (by positivity)
  refine ⟨exp (-s^2) * (h*(1-(1+E)⁻¹)), -(ρ:ℂ)*z + ε*Complex.I*z,
    mul_pos (exp_pos _) (mul_pos hhp (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))),?_,?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_mul,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε,Complex.norm_I,mul_one]
    refine (add_le_add (mul_le_mul_of_nonneg_right hρ (norm_nonneg z))
      (mul_le_mul_of_nonneg_right hd (norm_nonneg z))).trans ?_
    change _ ≤ 1/(8*(1+s))
    have hl : 0 < 1+s := by linarith
    have hn : ‖z‖ ≤ 1+s := by unfold s; nlinarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show 24 ≤ (1+s)^2 by nlinarith) hl.le]
  · change (exp (-s^2):ℂ) * ((h:ℂ)*(((1-(1+E)⁻¹:ℝ):ℂ)*aux H e z -
      (((1+E)⁻¹:ℝ):ℂ)*z) + exp (-8*s)*Complex.I*z) = _
    have hE' : (E:ℂ) ≠ 0 := by exact_mod_cast he.ne'
    have h1' : 1+(E:ℂ) ≠ 0 := by exact_mod_cast (show 1+E ≠ 0 by linarith)
    have hh' : (h:ℂ) ≠ 0 := by exact_mod_cast hhp.ne'
    unfold ε ρ
    push_cast
    field_simp
    ring


theorem estimate {z w : ℂ} (hw : ‖w‖ ≤ 1/(8*(1+‖z‖^2))) :
    |w.re| ≤ 1/8 ∧ |w.im| ≤ 1/8 ∧ |w.im| ≤ D z.re z.im / 8 := by
  have ht := hw.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8) (by nlinarith))
  refine ⟨(Complex.abs_re_le_norm w).trans ht,(Complex.abs_im_le_norm w).trans ht,
    ((Complex.abs_im_le_norm w).trans hw).trans ?_⟩
  rw [D,← add_xy,X,Y]
  have hh := one_div_le_one_div_of_le (by positivity : 0 < 1+z.re^2)
    (show 1+z.re^2 ≤ 1+(z.re^2+z.im^2) by nlinarith)
  rw [show 1/(8*(1+(z.re^2+z.im^2))) = 1/(1+(z.re^2+z.im^2))/8 by field_simp]
  linarith [sq_nonneg (sin z.im)]

private theorem inward_bound {z w : ℂ} (hw : ‖w‖ ≤ 1/(8*(1+‖z‖^2))) (hx : 16 ≤ X z)
    (ha : A (H e z.re z.im) z.re z.im ≤ 0) :
    z.re * ((aux H e z).re + w.re) < -1 := by
  unfold X at hx
  have h1 : (1+z.im^2)*(-1+z.re^2*A (H e z.re z.im) z.re z.im) ≤ -1 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (1+z.im^2)*z.re^2 by positivity) ha]
  have h2 := sq_le_sq.mpr (show |w.re| ≤ |1/8| by
    simpa using (estimate hw).1)
  simp only [aux]
  nlinarith [sq_nonneg (z.re-w.re),mul_le_mul_of_nonneg_left h1 (sq_nonneg z.re)]

theorem Near.signs (h : Near F H e R) (hh : BandScore U H) (hr : 8 ≤ R) :
    Signs F H e R := by
  constructor
  · intro z hz hy
    obtain ⟨c,w,hc,hw,hf⟩ := h z hz
    have hD := D_pos z.re z.im
    have hv := mul_le_mul_of_nonneg_left (estimate hw).2.2 (abs_nonneg z.im)
    have hm : z.im*w.im ≤ |z.im| * |w.im| := by rw [← abs_mul]; exact le_abs_self _
    unfold Y at hy
    have hb : z.im^2 ≤ 1/8*|z.im| → False := by
      intro h'
      nlinarith [sq_abs z.im]
    have hg := mul_lt_mul_of_pos_right (lt_of_not_ge hb) hD
    have hd : z.im*((aux H e z).im+w.im) < 0 := by simp only [aux]; linarith
    simp [dy,hf]
    linarith [mul_neg_of_pos_of_neg hc hd]
  · intro z hz hy
    obtain ⟨c,w,hc,hw,hf⟩ := h z hz
    have ha := A_neg_of_low_height (hh.nonneg e z.re z.im)
      (abs_le_of_sq_le_sq (show z.im^2 ≤ 1^2 by simpa [Y] using hy) zero_le_one) z.re
    have hx : 16 ≤ X z := by nlinarith [add_xy z]
    have h₁ := inward_bound hw hx ha.le
    have h₂ : z.im*((aux H e z).im+w.im) < 1 := by
      have hv : |z.im| ≤ 1 := by unfold Y at hy; nlinarith [sq_abs z.im]
      have hh' := mul_le_mul hv (estimate hw).2.1 (abs_nonneg _) zero_le_one
      rw [← abs_mul] at hh'
      simp only [aux]
      linarith [le_abs_self (z.im*w.im),mul_nonneg (sq_nonneg z.im) (D_pos z.re z.im).le]
    simp [dx,dy,hf]
    linarith [mul_lt_mul_of_pos_left h₁ hc,mul_lt_mul_of_pos_left h₂ hc]
  · intro z hz hx ha
    obtain ⟨c,w,hc,hw,hf⟩ := h z hz
    simp [dx,hf]
    linarith [mul_lt_mul_of_pos_left (inward_bound hw hx ha) hc]

end Plane.Joint
