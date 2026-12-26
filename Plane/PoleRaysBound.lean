import Plane.PoleRaysPoints
import Plane.PoleRaysFlow
import Plane.SeriesOracleFold

/-!
# Effective bounds for the rescaled polynomial

The same natural number bounds the norm and the Lipschitz constant on
the prescribed closed disk. All estimates are obtained by finite sums
and products on the coefficient codes.
-/
noncomputable section
namespace Plane.Euler.Disk
open Plane.Evolution.PolynomialChart Finset
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : ℂ → ℝ} {g : ℂ → V} {R a b : ℕ}

def Est (R a : ℕ) (g : ℂ → V) : Prop :=
  ∀ x y, ‖x‖ ≤ (R:ℝ)+1 → ‖y‖ ≤ (R:ℝ)+1 →
    ‖g x‖ ≤ (a:ℝ) ∧ ‖g x - g y‖ ≤ (a:ℝ)*‖x-y‖

omit [NormedSpace ℝ V] in
theorem Est.const {z : V} (h : ‖z‖ ≤ (a:ℝ)) : Est R a (fun _ => z) := by
  intro x y _ _
  exact ⟨h,by rw [sub_self,norm_zero]; positivity⟩

theorem Est.smul (hf : Est R a f) (hg : Est R b g) :
    Est R (2*a*b) (fun z => f z • g z) := by
  intro x y hx hy
  obtain ⟨u,v⟩ := hf x y hx hy
  obtain ⟨p,q⟩ := hg x y hx hy
  have p' := (hg y x hy hx).1
  push_cast
  constructor
  · rw [norm_smul]
    exact (mul_le_mul u p (norm_nonneg _) (by positivity)).trans (by
      nlinarith [show 0 ≤ (a:ℝ)*b by positivity])
  · rw [show f x • g x - f y • g y =
        f x • (g x - g y) + (f x - f y) • g y by rw [smul_sub,sub_smul]; abel]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul]
    exact (add_le_add (mul_le_mul u q (norm_nonneg _) (by positivity))
      (mul_le_mul v p' (norm_nonneg _) (by positivity))).trans_eq (by ring)

theorem Est.pow (hf : Est R a f) (j : ℕ) :
    Est R ((2*a)^j) (fun z => f z ^ j) := by
  induction j with
  | zero =>
    simp only [pow_zero]
    exact Est.const (by simp)
  | succ j ih =>
    simpa only [pow_succ,smul_eq_mul,mul_comm] using hf.smul ih

omit [NormedSpace ℝ V] in
theorem Est.sum {n : ℕ} {A : ℕ → ℕ} {G : ℕ → ℂ → V}
    (h : ∀ i : ℕ, Est R (A i) (G i)) :
    Est R (∑ i ∈ range n, A i) (fun z => ∑ i ∈ range n, G i z) := by
  intro x y hx hy
  rw [Nat.cast_sum,← sum_sub_distrib,sum_mul]
  exact ⟨(norm_sum_le ..).trans (sum_le_sum fun i _ => (h i x y hx hy).1),
    (norm_sum_le ..).trans (sum_le_sum fun i _ => (h i x y hx hy).2)⟩

theorem estimate_re (R : ℕ) : Est R (R+1) Complex.re := by
  intro x y hx _
  rw [Nat.cast_add,Nat.cast_one,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨(Complex.abs_re_le_norm _).trans hx,(Complex.abs_re_le_norm (x-y)).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by simp))⟩

theorem estimate_im (R : ℕ) : Est R (R+1) Complex.im := by
  intro x y hx _
  rw [Nat.cast_add,Nat.cast_one,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨(Complex.abs_im_le_norm _).trans hx,(Complex.abs_im_le_norm (x-y)).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by simp))⟩

theorem estimate_speed (d R : ℕ) : Est R ((2 * (2*(R+1)))^d) (speed d) := by
  have h : Est R (2*(R+1)) (fun z : ℂ => (1+‖z‖^2)⁻¹) := by
    intro x y hx hy
    push_cast
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity)]
    constructor
    · exact (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))).trans
        (by linarith [Nat.cast_nonneg (α := ℝ) R])
    · have hp : 0 < (1+‖x‖^2)*(1+‖y‖^2) := by positivity
      rw [show (1+‖x‖^2)⁻¹-(1+‖y‖^2)⁻¹ = ((‖y‖-‖x‖)*(‖y‖+‖x‖))/((1+‖x‖^2)*(1+‖y‖^2))
          by field_simp; ring,abs_div,abs_of_pos hp,abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ‖y‖+‖x‖)]
      have he := abs_norm_sub_norm_le y x
      rw [norm_sub_rev] at he
      exact (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _)))).trans
        ((mul_le_mul he (by linarith : ‖y‖+‖x‖ ≤ 2*((R:ℝ)+1)) (by positivity)
          (norm_nonneg _)).trans_eq (mul_comm ..))
  unfold speed
  simpa only [inv_pow] using h.pow d

theorem shift_sum {E : Type} [AddCommMonoid E] (F : ℕ → E) (d : ℕ) :
    ∑ j ∈ Icc 1 d, F j = ∑ j ∈ range d, F (1+j) := by
  have he : Icc 1 d = Ico 1 (d+1) := by ext; simp
  rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel]

def monomialBound (R j i : ℕ) :=
  2*(2*(R+1))^i * (2*(R+1))^(j-i)

def formBound (c : ℕ → ℕ → ℕ) (R j : ℕ) :=
  ∑ i ∈ range (j+1), 2*monomialBound R j i*(2*Net.Series.radius (c j i))

def fieldBound (c : ℕ → ℕ → ℕ) (d R : ℕ) :=
  2*((2*(2*(R+1)))^d) * ∑ j ∈ range d, formBound c R (1+j)

theorem estimate_form (c : ℕ → ℕ → ℕ) (R j : ℕ) :
    Est R (formBound c R j) (forms (fun j i => point (c j i)) j) := by
  unfold formBound forms
  apply Est.sum
  intro i
  have hm : Est R (monomialBound R j i) (fun z => z.re^i*z.im^(j-i)) :=
    ((estimate_re R).pow i).smul ((estimate_im R).pow (j-i))
  apply hm.smul
  apply Est.const
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have he : vec (point (c j i)) = Net.pt (c j i) := by funext k; fin_cases k <;> rfl
  apply (point_le _).trans
  rw [he]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Net.Series.size_bound _)) (by norm_num)

theorem polynomial_bounds (c : ℕ → ℕ → ℕ) (d R : ℕ) :
    Bounds (field d (fun j i => point (c j i))) R (fieldBound c d R) := by
  have h : Est R (fieldBound c d R) (field d (fun j i => point (c j i))) := by
    unfold fieldBound field plane
    simp only [shift_sum]
    exact (estimate_speed d R).smul (Est.sum (fun j => estimate_form c R (1+j)))
  exact ⟨fun x hx => (h x x hx hx).1,fun x y hx hy => (h x y hx hy).2⟩

end Plane.Euler.Disk
