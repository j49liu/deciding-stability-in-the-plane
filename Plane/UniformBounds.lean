import Plane.UniformProfile

/-!
# Uniform estimates on shrinking disks about the positive real axis

We apply Cauchy's inequality on the disk of radius 1/2^e about s.
In the scaled coordinate v = 2^e s this is a unit disk. The Gaussian
absorbs the quadratic cost of both interpolation factors on that disk.
-/

noncomputable section
namespace Plane.Interpolation.Uniform
open Majorant
variable {R : ℕ → ℕ → Prop} (w : Schedule R)

private theorem gaussian {v : ℝ} {u : ℂ} (hu : ‖u - v‖ ≤ 1) :
    ‖Complex.exp (-100 * u^2)‖ ≤ Real.exp (200-50*v^2) := by
  have hr := (Complex.abs_re_le_norm _).trans hu
  have hi := (Complex.abs_im_le_norm _).trans hu
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hr hi
  have hr' : (u.re-v)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hi' : u.im^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [Complex.norm_exp,Real.exp_le_exp]
  norm_num [sq,Complex.mul_re]
  nlinarith [sq_nonneg (2*u.re-v)]

private theorem outer {s : ℝ} {z : ℂ} (hz : ‖z - s‖ ≤ 1) :
    ‖Complex.exp (1-Complex.exp z)‖ ≤ Real.exp 1 := by
  have hi := (Complex.abs_im_le_norm _).trans hz
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  have hi' : z.im^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hc : 0 ≤ Real.cos z.im := by linarith [Real.one_sub_sq_div_two_le_cos (x := z.im)]
  rw [Complex.norm_exp,Real.exp_le_exp,Complex.sub_re,Complex.one_re,Complex.exp_re]
  exact sub_le_self _ (mul_nonneg (Real.exp_pos _).le hc)

private theorem squares {k : ℕ} (hk : 1 ≤ k) {z u : ℂ} (hz : ‖z‖ ≤ k) (hu : ‖u‖ ≤ k) :
    ‖I z^2 + A w u^2‖ ≤ Real.exp (1+20*(k:ℝ)^2) := by
  have hq : (series k : ℝ) ≤ 10*(k:ℝ)^2 := by
    have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold series product
    push_cast
    nlinarith
  have hp : product k ≤ series k := Nat.le_add_left _ _
  have hi := (B_le Odd hz).trans (Real.exp_le_exp.mpr ((Nat.cast_le.mpr hp).trans hq))
  have ha := (A_le w hu).trans (Real.exp_le_exp.mpr hq)
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow,norm_pow]
  apply add_bound
  · refine (pow_le_pow_left₀ (norm_nonneg _) hi _).trans_eq ?_
    rw [sq,← Real.exp_add]
    congr 1
    ring
  · refine (pow_le_pow_left₀ (norm_nonneg _) ha _).trans_eq ?_
    rw [sq,← Real.exp_add]
    congr 1
    ring

theorem shrink (e : ℕ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : ‖z - s‖ ≤ 1/2^e) :
    ‖damped w e z‖ ≤ Real.exp (400-(2^e*s)^2) := by
  let v := 2^e*s
  let u := (2:ℂ)^e*z
  let k := ⌈v+1⌉₊
  have hc : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  have hv : 0 ≤ v := by unfold v; positivity
  have hk : v+1 ≤ k := Nat.le_ceil _
  have hk' : (k:ℝ) ≤ v+2 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ v+1 by linarith)]
  have hu : ‖u - v‖ ≤ 1 := by
    unfold u v
    push_cast
    rw [← mul_sub,norm_mul,norm_pow,Complex.norm_ofNat,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hz
  have ht : ‖u‖ ≤ k := by
    have ha := norm_le_norm_sub_add u (v:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv] at ha
    linarith
  have ht' : ‖z‖ ≤ k := by
    unfold u at ht
    rw [norm_mul,norm_pow,Complex.norm_ofNat] at ht
    exact (le_mul_of_one_le_left (norm_nonneg _) hc).trans ht
  have hz' : ‖z-s‖ ≤ 1 := hz.trans (div_le_one_of_le₀ hc (by positivity))
  have h1 : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith)
  have hb := squares w h1 ht' ht
  unfold damped extension
  rw [norm_mul,norm_mul]
  refine (mul_le_mul (gaussian hu) (mul_le_mul (outer hz') hb (norm_nonneg _)
    (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  change _ ≤ 400-v^2
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg k : (0:ℝ) ≤ k) hk' 2,sq_nonneg (v-2)]

theorem estimate (e : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖radial w e s‖ ≤ Real.exp 400 ∧ ‖deriv (radial w e) s‖ * s ≤ Real.exp 400 := by
  have hv := shrink w e hs (z := s) (by rw [sub_self,norm_zero]; positivity)
  rw [← real,Complex.norm_real] at hv
  refine ⟨hv.trans (Real.exp_le_exp.mpr (sub_le_self _ (sq_nonneg _))),?_⟩
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := (s:ℂ)) (show (0:ℝ) < 1/2^e by positivity) (entire w e).diffContOnCl
    (fun z hz => shrink w e hs (z := z) (by simpa [dist_eq_norm] using (Metric.mem_sphere.mp hz).le))
  have hr := ((entire w e s).hasDerivAt.real_of_complex).deriv
  simp only [← real,Complex.ofReal_re] at hr
  rw [hr,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans hd) hs).trans ?_
  rw [div_div_eq_mul_div,div_one,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (show (2:ℝ)^e*s ≤ Real.exp ((2^e*s)^2) from ?_)
    (Real.exp_pos _).le).trans_eq ?_
  · nlinarith [Real.add_one_le_exp ((2^e*s)^2),sq_nonneg (2^e*s-1/2)]
  · rw [← Real.exp_add,sub_add_cancel]

end Plane.Interpolation.Uniform
