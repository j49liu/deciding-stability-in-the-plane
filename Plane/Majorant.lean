import Mathlib

/-!
# Polynomial bounds on shrinking complex neighborhoods

A single exponent for all parameters controls center values, the radius of
holomorphy, and the change from the center. The centers need not form
a compact set. Each sine step requires a real value at its center.
-/

noncomputable section
namespace Plane.Tame
open Set Metric

abbrev Z := Fin 2 → ℂ

variable {α : Type}

def Family (D : Set α) (U : α → ℝ) (I : α → Z) (f : α → Z → ℂ) :=
  ∃ k : ℕ, ∀ x ∈ D, ‖f x (I x)‖ ≤ U x ^ k ∧
    ∀ w : Z, ‖w - I x‖ < (U x ^ k)⁻¹ →
      AnalyticAt ℂ (f x) w ∧ ‖f x w - f x (I x)‖ ≤ U x ^ k * ‖w - I x‖

variable {D : Set α} {U : α → ℝ} {I : α → Z} {f g : α → Z → ℂ}

private theorem shrink {u r : ℝ} {k n : ℕ} (hu : 1 ≤ u) (hk : k ≤ n)
    (hr : r < (u ^ n)⁻¹) : r < (u ^ k)⁻¹ := by
  have hp := zero_lt_one.trans_le hu
  exact hr.trans_le (inv_anti₀ (by positivity) (pow_le_pow_right₀ hu hk))

private theorem small_change {u r : ℝ} {k : ℕ} (hu : 1 ≤ u) (hr : r < (u ^ k)⁻¹) :
    u ^ k * r < 1 := by
  have hp := zero_lt_one.trans_le hu
  rw [mul_comm,← lt_div_iff₀ (by positivity : 0 < u^k),one_div]
  exact hr

variable (hu : ∀ x ∈ D, 2 ≤ U x)
include hu

theorem family_parameter {a : α → ℂ} (ha : ∃ k : ℕ, ∀ x ∈ D, ‖a x‖ ≤ U x ^ k) :
    Family D U I (fun x _ => a x) := by
  obtain ⟨k,hk⟩ := ha
  refine ⟨k,fun x hx => ⟨hk x hx,fun w _ => ⟨analyticAt_const,?_⟩⟩⟩
  rw [sub_self,norm_zero]
  have hp : 0 < U x := by linarith [hu x hx]
  positivity

theorem family_const (a : ℂ) : Family D U I (fun _ _ => a) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ‖a‖ (by norm_num : (1:ℝ) < 2)
  refine ⟨k,fun x hx => ⟨hk.le.trans (pow_le_pow_left₀ (by norm_num) (hu x hx) _),
    fun w _ => ⟨analyticAt_const,?_⟩⟩⟩
  have hp : 0 < U x := by linarith [hu x hx]
  rw [sub_self,norm_zero]
  positivity

theorem family_coord (i : Fin 2) (hi : ∃ k : ℕ, ∀ x ∈ D, ‖I x i‖ ≤ U x ^ k) :
    Family D U I (fun _ w => w i) := by
  obtain ⟨k,hk⟩ := hi
  refine ⟨k,fun x hx => ⟨hk x hx,fun w _ => ⟨?_,?_⟩⟩⟩
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt w
  exact (norm_le_pi_norm (w-I x) i).trans (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (by linarith [hu x hx])))

theorem Family.add (hf : Family D U I f) (hg : Family D U I g) :
    Family D U I (fun x w => f x w + g x w) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨k+l+1,fun x hx => ?_⟩
  have h₁ : 1 ≤ U x := by linarith [hu x hx]
  have hb : U x^k + U x^l ≤ U x^(k+l+1) := by
    rw [pow_succ]
    have ha := pow_le_pow_right₀ h₁ (show k ≤ k+l by omega)
    have hb := pow_le_pow_right₀ h₁ (show l ≤ k+l by omega)
    have hc := one_le_pow₀ (n := k+l) h₁
    nlinarith [hu x hx]
  obtain ⟨hf,df⟩ := hk x hx
  obtain ⟨hg,dg⟩ := hl x hx
  refine ⟨(norm_add_le _ _).trans ((add_le_add hf hg).trans hb),fun w hw => ?_⟩
  obtain ⟨hf',hdf⟩ := df w (shrink h₁ (by omega) hw)
  obtain ⟨hg',hdg⟩ := dg w (shrink h₁ (by omega) hw)
  refine ⟨hf'.add hg',?_⟩
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add hdf hdg).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)


theorem Family.mul (hf : Family D U I f) (hg : Family D U I g) :
    Family D U I (fun x w => f x w * g x w) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨k+l+2,fun x hx => ?_⟩
  have h₁ : 1 ≤ U x := by linarith [hu x hx]
  have hp := zero_lt_one.trans_le h₁
  obtain ⟨hf,df⟩ := hk x hx
  obtain ⟨hg,dg⟩ := hl x hx
  constructor
  · rw [norm_mul]
    refine (mul_le_mul hf hg (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h₁ (by omega)
  intro w hw
  have hr : ‖w-I x‖ < (U x^k)⁻¹ := shrink h₁ (by omega) hw
  obtain ⟨hf',hdf⟩ := df w hr
  obtain ⟨hg',hdg⟩ := dg w (shrink h₁ (by omega) hw)
  refine ⟨hf'.mul hg',?_⟩
  have hwf : ‖f x w‖ ≤ 2 * U x^k := by
    have ht := norm_sub_norm_le (f x w) (f x (I x))
    linarith [small_change h₁ hr,one_le_pow₀ (n := k) h₁]
  rw [show f x w * g x w - f x (I x) * g x (I x) =
      f x w * (g x w - g x (I x)) + (f x w - f x (I x)) * g x (I x) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul hwf hdg (norm_nonneg _) (by positivity))
    (mul_le_mul hdf hg (norm_nonneg _) (by positivity))).trans ?_
  calc
    _ = U x^(k+l) * 3 * ‖w-I x‖ := by rw [pow_add]; ring
    _ ≤ _ := by
      rw [pow_add _ (k+l)]
      have ht : 3 ≤ U x^2 := by nlinarith [hu x hx]
      gcongr

theorem Family.neg (hf : Family D U I f) : Family D U I (fun x w => -f x w) := by
  simpa using Family.mul hu (family_const hu (-1)) hf

theorem Family.sub (hf : Family D U I f) (hg : Family D U I g) :
    Family D U I (fun x w => f x w - g x w) := by
  simpa only [sub_eq_add_neg] using Family.add hu hf (Family.neg hu hg)

theorem Family.pow (hf : Family D U I f) (n : ℕ) : Family D U I (fun x w => f x w ^ n) := by
  induction n with
  | zero => simpa using (family_const (I := I) hu 1)
  | succ n ih => simpa only [pow_succ] using Family.mul hu ih hf


omit hu in
private theorem sin_control {z w : ℂ} (hz : z.im = 0) (hw : ‖w-z‖ < 1) :
    ‖Complex.sin w - Complex.sin z‖ ≤ 4*‖w-z‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ => Complex.differentiable_sin u) ?_ (convex_ball z 1)
    (mem_ball_self zero_lt_one) (by rwa [mem_ball,dist_eq_norm])
  intro u hu'
  have hi : |u.im| ≤ 1 := by
    rw [mem_ball,dist_eq_norm] at hu'
    simpa [hz] using (Complex.abs_im_le_norm (u-z)).trans hu'.le
  have h₁ := Real.exp_le_exp.mpr (abs_le.mp hi).2
  have h₂ := Real.exp_le_exp.mpr (show -u.im ≤ 1 by linarith [(abs_le.mp hi).1])
  rw [(Complex.hasDerivAt_sin _).deriv,Complex.cos,norm_div,Complex.norm_two]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simp only [Complex.norm_exp,Complex.mul_I_re,Complex.neg_im,neg_neg]
  linarith [Real.exp_one_lt_d9]

theorem Family.sin (hf : Family D U I f) (hr : ∀ x ∈ D, (f x (I x)).im = 0) :
    Family D U I (fun x w => Complex.sin (f x w)) := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k+2,fun x hx => ?_⟩
  have h₁ : 1 ≤ U x := by linarith [hu x hx]
  have hp := zero_lt_one.trans_le h₁
  constructor
  · have he : f x (I x) = ((f x (I x)).re : ℂ) := by
      apply Complex.ext <;> simp [hr _ hx]
    change ‖Complex.sin (f x (I x))‖ ≤ _
    rw [he,← Complex.ofReal_sin,Complex.norm_real,Real.norm_eq_abs]
    exact (Real.abs_sin_le_one _).trans (one_le_pow₀ h₁)
  intro w hw
  have ht : ‖w-I x‖ < (U x^k)⁻¹ := shrink h₁ (by omega) hw
  obtain ⟨ha,hb⟩ := (hk x hx).2 w ht
  refine ⟨Complex.analyticAt_sin.comp ha,?_⟩
  refine (sin_control (hr _ hx) (hb.trans_lt (small_change h₁ ht))).trans ?_
  have hc : 4 ≤ U x^2 := by nlinarith [hu x hx]
  rw [pow_add,mul_comm (U x^k),mul_assoc]
  exact mul_le_mul hc hb (norm_nonneg _) (sq_nonneg _)


theorem Family.inv (hf : Family D U I f)
    (hl : ∃ m : ℕ, ∀ x ∈ D, (U x ^ m)⁻¹ ≤ ‖f x (I x)‖) :
    Family D U I (fun x w => (f x w)⁻¹) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨m,hm⟩ := hl
  refine ⟨k+m+m+1,fun x hx => ?_⟩
  have h₁ : 1 ≤ U x := by linarith [hu x hx]
  have hp := zero_lt_one.trans_le h₁
  have hm' := hm x hx
  have h₀ : 0 < (U x^m)⁻¹ := by positivity
  have hn := norm_pos_iff.mp (h₀.trans_le hm')
  have hrec : ‖f x (I x)‖⁻¹ ≤ U x^m := by
    simpa using inv_anti₀ h₀ hm'
  constructor
  · rw [norm_inv]
    exact hrec.trans (pow_le_pow_right₀ h₁ (by omega))
  intro w hw
  obtain ⟨ha,hb⟩ := (hk x hx).2 w (shrink h₁ (by omega) hw)
  have hd : ‖f x w - f x (I x)‖ < (U x^m)⁻¹ / 2 := by
    have hh : ‖w-I x‖ < (U x^(k+m+1))⁻¹ := shrink h₁ (by omega) hw
    have ht := small_change h₁ hh
    rw [pow_succ,pow_add] at ht
    refine hb.trans_lt ?_
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2),← one_div,
      lt_div_iff₀ (by positivity : 0 < U x^m)]
    calc
      _ = U x^k * U x^m * 2 * ‖w-I x‖ := by ring
      _ ≤ U x^k * U x^m * U x * ‖w-I x‖ := by gcongr; exact hu x hx
      _ < _ := ht
  have hwf : (U x^m)⁻¹ / 2 ≤ ‖f x w‖ := by
    have hd' := norm_sub_norm_le (f x (I x)) (f x w)
    rw [norm_sub_rev] at hd'
    linarith
  have hp' : 0 < (U x^m)⁻¹ / 2 := by positivity
  have hn' := norm_pos_iff.mp (hp'.trans_le hwf)
  have hrec' : ‖f x w‖⁻¹ ≤ 2 * U x^m := by
    simpa [div_eq_mul_inv,mul_comm] using inv_anti₀ hp' hwf
  refine ⟨ha.inv hn',?_⟩
  change ‖(f x w)⁻¹ - (f x (I x))⁻¹‖ ≤ _
  rw [inv_sub_inv' hn' hn,norm_mul,norm_mul,norm_inv,norm_inv,norm_sub_rev]
  calc
    _ ≤ 2 * U x^m * (U x^k * ‖w-I x‖) * U x^m := by gcongr
    _ = U x^(k+m+m) * 2 * ‖w-I x‖ := by rw [pow_add,pow_add]; ring
    _ ≤ _ := by rw [pow_succ]; gcongr; exact hu x hx

end Plane.Tame
