import Mathlib

/-!
# Arithmetic rules for an explicit complex radius

At a real scale u ≥ 2, the exponent k controls the value at the
center, the reciprocal radius of analyticity and the variation
from the center. The rules give integer exponents for each operation.
-/
noncomputable section
namespace Plane.RadiusRule
open Metric

abbrev Z := Fin 2 → ℂ

def Control (x : Z) (u : ℝ) (k : ℕ) (f : Z → ℂ) :=
  ‖f x‖ ≤ u^k ∧ ∀ w : Z, ‖w - x‖ < (u^k)⁻¹ →
    AnalyticAt ℂ f w ∧ ‖f w - f x‖ ≤ u^k * ‖w - x‖

private theorem shrink {u r : ℝ} {k n : ℕ} (hu : 1 ≤ u) (hk : k ≤ n)
    (hr : r < (u ^ n)⁻¹) : r < (u ^ k)⁻¹ := by
  have hp := zero_lt_one.trans_le hu
  exact hr.trans_le (inv_anti₀ (by positivity) (pow_le_pow_right₀ hu hk))

private theorem small_change {u r : ℝ} {k : ℕ} (hu : 1 ≤ u) (hr : r < (u ^ k)⁻¹) :
    u ^ k * r < 1 := by
  have hp := zero_lt_one.trans_le hu
  rw [mul_comm, ← lt_div_iff₀ (by positivity : 0 < u^k), one_div]
  exact hr

private theorem sin_control {z w : ℂ} (hz : z.im = 0) (hw : ‖w-z‖ < 1) :
    ‖Complex.sin w - Complex.sin z‖ ≤ 4 * ‖w-z‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ => Complex.differentiable_sin u) ?_ (convex_ball z 1)
    (mem_ball_self zero_lt_one) (by rwa [mem_ball, dist_eq_norm])
  intro u hu
  have hi : |u.im| ≤ 1 := by
    rw [mem_ball, dist_eq_norm] at hu
    simpa [hz] using (Complex.abs_im_le_norm (u-z)).trans hu.le
  have h₁ := Real.exp_le_exp.mpr (abs_le.mp hi).2
  have h₂ := Real.exp_le_exp.mpr (show -u.im ≤ 1 by linarith [(abs_le.mp hi).1])
  rw [(Complex.hasDerivAt_sin _).deriv, Complex.cos, norm_div, Complex.norm_two]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simp only [Complex.norm_exp, Complex.mul_I_re, Complex.neg_im, neg_neg]
  linarith [Real.exp_one_lt_d9]

namespace Control
variable {x : Z} {u : ℝ} {k l m : ℕ} {f g : Z → ℂ} (hu : 2 ≤ u)
include hu

theorem const {a : ℂ} (ha : ‖a‖ ≤ u^k) : Control x u k (fun _ => a) := by
  refine ⟨ha, fun w _ => ⟨analyticAt_const, ?_⟩⟩
  rw [sub_self, norm_zero]
  exact mul_nonneg (zero_le_one.trans (one_le_pow₀ (one_le_two.trans hu))) (norm_nonneg _)

theorem coord (i : Fin 2) (hi : ‖x i‖ ≤ u^k) : Control x u k (fun w => w i) := by
  refine ⟨hi, fun w _ => ⟨?_, ?_⟩⟩
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt w
  exact (norm_le_pi_norm (w-x) i).trans (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (one_le_two.trans hu)))

theorem mono (hf : Control x u k f) (hl : k ≤ l) : Control x u l f := by
  have hu' := one_le_two.trans hu
  have hk := pow_le_pow_right₀ hu' hl
  refine ⟨hf.1.trans hk, fun w hw => ?_⟩
  obtain ⟨ha, hb⟩ := hf.2 w (shrink hu' hl hw)
  exact ⟨ha, hb.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))⟩

theorem add (hf : Control x u k f) (hg : Control x u l g) :
    Control x u (k+l+1) (fun w => f w + g w) := by
  have h₁ := one_le_two.trans hu
  have hb : u^k + u^l ≤ u^(k+l+1) := by
    rw [pow_succ]
    have ha := pow_le_pow_right₀ h₁ (show k ≤ k+l by omega)
    have hb := pow_le_pow_right₀ h₁ (show l ≤ k+l by omega)
    nlinarith [one_le_pow₀ (n := k+l) h₁]
  refine ⟨(norm_add_le _ _).trans ((add_le_add hf.1 hg.1).trans hb), fun w hw => ?_⟩
  obtain ⟨ha, df⟩ := hf.2 w (shrink h₁ (by omega) hw)
  obtain ⟨hb', dg⟩ := hg.2 w (shrink h₁ (by omega) hw)
  refine ⟨ha.add hb', ?_⟩
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add df dg).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem mul (hf : Control x u k f) (hg : Control x u l g) :
    Control x u (k+l+2) (fun w => f w * g w) := by
  have h₁ := one_le_two.trans hu
  have hp := zero_lt_one.trans_le h₁
  constructor
  · rw [norm_mul]
    refine (mul_le_mul hf.1 hg.1 (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h₁ (by omega)
  intro w hw
  have hr : ‖w-x‖ < (u^k)⁻¹ := shrink h₁ (by omega) hw
  obtain ⟨ha, df⟩ := hf.2 w hr
  obtain ⟨hb, dg⟩ := hg.2 w (shrink h₁ (by omega) hw)
  refine ⟨ha.mul hb, ?_⟩
  have hwf : ‖f w‖ ≤ 2 * u^k := by
    linarith [norm_sub_norm_le (f w) (f x), hf.1, small_change h₁ hr, one_le_pow₀ (n := k) h₁]
  rw [show f w * g w - f x * g x =
      f w * (g w - g x) + (f w - f x) * g x by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul hwf dg (norm_nonneg _) (by positivity))
    (mul_le_mul df hg.1 (norm_nonneg _) (by positivity))).trans ?_
  calc
    _ = u^(k+l) * 3 * ‖w-x‖ := by rw [pow_add]; ring
    _ ≤ _ := by
      rw [pow_add _ (k+l)]
      have ht : 3 ≤ u^2 := by nlinarith
      gcongr

theorem sin (hf : Control x u k f) (hr : (f x).im = 0) :
    Control x u (k+2) (fun w => Complex.sin (f w)) := by
  have h₁ := one_le_two.trans hu
  constructor
  · have he : f x = ((f x).re : ℂ) := by apply Complex.ext <;> simp [hr]
    change ‖Complex.sin (f x)‖ ≤ _
    rw [he, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.abs_sin_le_one _).trans (one_le_pow₀ h₁)
  intro w hw
  have ht : ‖w-x‖ < (u^k)⁻¹ := shrink h₁ (by omega) hw
  obtain ⟨ha, hb⟩ := hf.2 w ht
  refine ⟨Complex.analyticAt_sin.comp ha, ?_⟩
  refine (sin_control hr (hb.trans_lt (small_change h₁ ht))).trans ?_
  have hc : 4 ≤ u^2 := by nlinarith
  rw [pow_add, mul_comm (u^k), mul_assoc]
  exact mul_le_mul hc hb (norm_nonneg _) (sq_nonneg _)

theorem inv (hf : Control x u k f) (hl : (u^m)⁻¹ ≤ ‖f x‖) :
    Control x u (k+m+m+1) (fun w => (f w)⁻¹) := by
  have h₁ := one_le_two.trans hu
  have hp := zero_lt_one.trans_le h₁
  have h₀ : 0 < (u^m)⁻¹ := by positivity
  have hn := norm_pos_iff.mp (h₀.trans_le hl)
  have hrec : ‖f x‖⁻¹ ≤ u^m := by simpa using inv_anti₀ h₀ hl
  constructor
  · rw [norm_inv]
    exact hrec.trans (pow_le_pow_right₀ h₁ (by omega))
  intro w hw
  obtain ⟨ha, hb⟩ := hf.2 w (shrink h₁ (by omega) hw)
  have hd : ‖f w - f x‖ < (u^m)⁻¹ / 2 := by
    have hh : ‖w-x‖ < (u^(k+m+1))⁻¹ := shrink h₁ (by omega) hw
    have ht := small_change h₁ hh
    rw [pow_succ, pow_add] at ht
    refine hb.trans_lt ?_
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2), ← one_div,
      lt_div_iff₀ (by positivity : 0 < u^m)]
    calc
      _ = u^k * u^m * 2 * ‖w-x‖ := by ring
      _ ≤ u^k * u^m * u * ‖w-x‖ := by gcongr
      _ < _ := ht
  have hwf : (u^m)⁻¹ / 2 ≤ ‖f w‖ := by
    have hd' := norm_sub_norm_le (f x) (f w)
    rw [norm_sub_rev] at hd'
    linarith
  have hp' : 0 < (u^m)⁻¹ / 2 := by positivity
  have hn' := norm_pos_iff.mp (hp'.trans_le hwf)
  have hrec' : ‖f w‖⁻¹ ≤ 2 * u^m := by
    simpa [div_eq_mul_inv, mul_comm] using inv_anti₀ hp' hwf
  refine ⟨ha.inv hn', ?_⟩
  change ‖(f w)⁻¹ - (f x)⁻¹‖ ≤ _
  rw [inv_sub_inv' hn' hn, norm_mul, norm_mul, norm_inv, norm_inv, norm_sub_rev]
  calc
    _ ≤ 2 * u^m * (u^k * ‖w-x‖) * u^m := by gcongr
    _ = u^(k+m+m) * 2 * ‖w-x‖ := by rw [pow_add, pow_add]; ring
    _ ≤ _ := by rw [pow_succ]; gcongr

end Control
end Plane.RadiusRule
