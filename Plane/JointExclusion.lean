import Plane.JointProduct

/-!
# Exclusion by the maximum of the vertical coordinate

Below unit height the radial velocity cannot vanish off the designated
circles. Above unit height a zero of the vertical velocity forces the
radial velocity to have one strict sign on the entire circle.
-/

noncomputable section
namespace Plane.Joint
open Real Escape

variable {U : ℕ → ℕ → Prop} {K : ℕ → ℝ → ℝ} {H : Formula} {e j : ℕ}

private theorem radial_aux (H : Formula) (e : ℕ) (z : ℂ) :
    inner ℝ z (aux H e z) =
      X z*(1+Y z)*(-1+X z*A (H e z.re z.im) z.re z.im) - Y z*D z.re z.im := by
  rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  simp only [aux,X,Y]
  ring

theorem radial_product (L : ℝ → ℝ) (G : ℂ → ℂ) (w : ℂ) :
    let s := ‖w‖^2
    let h := L s - 1
    inner ℝ w (rescaled L G w) =
      exp (-s^2) * h * (h^2 * inner ℝ w (G w) - exp (-4*s)*s) := by
  intro s h
  rw [product,real_inner_smul_right,real_inner_smul_right,← mul_assoc,← exp_add,
    show -‖w‖^2+(-(‖w‖^2)^2+‖w‖^2) = -(‖w‖^2)^2 by ring]
  have hb (h r t : ℝ) (v : ℂ) : inner ℝ w (numerator h r t w v) =
      h*(h^2*inner ℝ w v - r*‖w‖^2) := by
    simp only [Complex.inner,numerator,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,← Complex.ofReal_pow]
    rw [← add_xy]
    unfold X Y
    ring
  rw [hb,mul_assoc]

theorem low_zero (hh : BandScore U H) {z : ℂ} (hy : Y z ≤ 1) (hz : z ≠ 0)
    (hn : K j (‖z‖^2) ≠ 1) : inner ℝ z (rescaled (K j) (aux H e) z) ≠ 0 := by
  have ha := A_neg_of_low_height (hh.nonneg e z.re z.im)
    (abs_le_of_sq_le_sq (show z.im^2 ≤ 1^2 by simpa [Y] using hy) zero_le_one) z.re
  have hx : 0 ≤ X z := sq_nonneg _
  have hv : 0 ≤ Y z := sq_nonneg _
  have ht : inner ℝ z (aux H e z) ≤ 0 := by
    rw [radial_aux]
    exact sub_nonpos.mpr (le_trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (add_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos hx ha.le)))
      (mul_nonneg hv (D_pos _ _).le))
  rw [radial_product]
  exact mul_ne_zero (mul_ne_zero (exp_pos _).ne' (sub_ne_zero.mpr hn))
    (sub_neg_of_lt (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht)
      (mul_pos (exp_pos _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))))).ne

private theorem aux_bound (hh : BandScore U H) (e : ℕ) (w : ℂ) :
    inner ℝ w (aux H e w) ≤ 2*‖w‖^2*(1+‖w‖^2)*‖w‖^2 := by
  have hx : 0 ≤ X w := sq_nonneg _
  have hy : 0 ≤ Y w := sq_nonneg _
  have h₁ : X w ≤ ‖w‖^2 := by linarith [add_xy w]
  have h₂ : Y w ≤ ‖w‖^2 := by linarith [add_xy w]
  rw [radial_aux]
  refine (sub_le_self _ (mul_nonneg hy (D_pos _ _).le)).trans ?_
  calc
    _ ≤ X w*(1+Y w)*(2*X w) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [A_upper (hh.nonneg e w.re w.im) w.re w.im]
    _ ≤ ‖w‖^2*(1+‖w‖^2)*(2*‖w‖^2) := by gcongr
    _ = _ := by ring

private theorem exp_bound {s : ℝ} (hs : 0 ≤ s) : 2*s*(1+s) < exp (4*s) := by
  have he : (1+s)^4 ≤ exp (4*s) := by
    rw [show 4*s = (4:ℕ)*s by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp s]) _
  exact lt_of_lt_of_le (by nlinarith [show 0 ≤ s^3 by positivity,show 0 ≤ s^4 by positivity]) he


private theorem height_eq {z : ℂ} (hz : dy (rescaled (K j) (aux H e)) z = 0) :
    let s := ‖z‖^2
    let r := exp (-4*s)
    let h := K j s - 1
    h * (h^2 * D z.re z.im + r) * Y z = (r+h^2) * r^2 * (z.re*z.im) := by
  intro s r h
  rw [dy,product,Complex.smul_im,Complex.smul_im] at hz
  have he : exp (-8*s) = r^2 := by
    rw [show -8*s = -4*s + -4*s by ring,exp_add]
    exact (sq _).symm
  have hi (x r t : ℝ) :
      (numerator x r t z (aux H e z)).im =
        -x * (x^2*D z.re z.im + r)*z.im + (r+x^2)*t*z.re := by
    simp only [numerator,aux,← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  rw [hi,smul_eq_mul,smul_eq_mul,he] at hz
  have ht : exp (-s) * exp (-s^2+s) * 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ ht
  unfold Y h r s at *
  linear_combination -hz

private theorem small_height {z : ℂ} (hy : 1 ≤ Y z)
    (hz : dy (rescaled (K j) (aux H e)) z = 0) :
    |K j (‖z‖^2) - 1| < exp (-4*‖z‖^2) := by
  let s := ‖z‖^2
  let r := exp (-4*s)
  let h := K j s - 1
  let d := h^2*D z.re z.im + r
  have hs : 0 ≤ s := sq_nonneg _
  have hr : 0 < r := exp_pos _
  have hd : 0 < d := add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (D_pos _ _).le) hr
  have hxy : |z.re*z.im| ≤ s := by
    rw [abs_mul]
    exact (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _) (abs_nonneg _)
      (norm_nonneg _)).trans_eq (sq _).symm
  have hD : 1 ≤ D z.re z.im * (1+s) := by
    have hx : z.re^2 ≤ s := by unfold s; rw [← add_xy,X,Y]; nlinarith
    rw [← div_le_iff₀ (by positivity : 0 < 1+s)]
    exact (one_div_le_one_div_of_le (by positivity : 0 < 1+z.re^2) (by linarith)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  have hb : r+h^2 ≤ d*(1+s) := by
    unfold d
    linarith [mul_le_mul_of_nonneg_left hD (sq_nonneg h),mul_nonneg hr.le hs]
  have hsm : r*((1+s)*s) < 1 := by
    unfold r
    rw [neg_mul,exp_neg,inv_mul_lt_iff₀ (exp_pos _)]
    nlinarith [exp_bound hs]
  have he : h*d*Y z = (r+h^2)*r^2*(z.re*z.im) := height_eq hz
  have ha := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_pos hd,abs_of_pos (zero_lt_one.trans_le hy),
    abs_mul,abs_of_pos (by positivity : 0 < (r+h^2)*r^2)] at ha
  apply lt_of_mul_lt_mul_right _ hd.le
  change |h| *d < r*d
  calc
    _ ≤ |h| *d*Y z := le_mul_of_one_le_right (by positivity) hy
    _ = _ := ha
    _ ≤ d*(1+s)*r^2*s := by gcongr
    _ = r*d*(r*((1+s)*s)) := by ring
    _ < r*d := mul_lt_of_lt_one_right (by positivity) hsm


theorem high_zero (hh : BandScore U H) {z : ℂ} (hy : 1 ≤ Y z)
    (hz : dy (rescaled (K j) (aux H e)) z = 0) (hn : K j (‖z‖^2) ≠ 1) :
    ∀ w : ℂ, ‖w‖ = ‖z‖ →
      (K j (‖z‖^2) - 1) * inner ℝ w (rescaled (K j) (aux H e) w) < 0 := by
  intro w hw
  let s := ‖z‖^2
  let h := K j s - 1
  let r := exp (-4*s)
  have hs : 0 < s := by
    have hx : 0 ≤ X z := sq_nonneg _
    unfold s
    linarith [add_xy z]
  have hp : 0 < h^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  have hr : 0 < r := exp_pos _
  have ht : h^2 ≤ r^2 := by
    rw [← sq_abs h]
    exact pow_le_pow_left₀ (abs_nonneg _) (small_height hy hz).le _
  have he : 2*s*(1+s) < r⁻¹ := by
    unfold r
    rw [neg_mul,exp_neg,inv_inv]
    exact exp_bound hs.le
  have ha := aux_bound hh e w
  rw [hw] at ha
  have hb : h^2 * inner ℝ w (aux H e w) < r*s := by
    calc
      _ ≤ h^2 * (2*s*(1+s)*s) := mul_le_mul_of_nonneg_left ha hp.le
      _ ≤ r^2 * (2*s*(1+s)*s) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ < r^2 * (r⁻¹ * s) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right he hs) (by positivity)
      _ = _ := by field_simp
  rw [radial_product,hw]
  change h * (exp (-s^2)*h * (h^2 * inner ℝ w (aux H e w)-r*s)) < 0
  rw [← mul_assoc,show h * (exp (-s^2)*h) = exp (-s^2)*h^2 by ring]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hb)

end Plane.Joint
