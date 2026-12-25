import Plane.ScoreSyntax
import Scalar.Penalty

/-!
# Testing one label in a multivariate polynomial penalty

We retain the natural witnesses of the scalar companion. An extra squared
residual compares the square of the vertical coordinate to the square of
the nonnegative label coordinate. This avoids any choice of sign of y.
-/

noncomputable section
namespace Plane.Score
open Scalar Scalar.Penalty Real

abbrev Coordinates (m : ℕ) := Option (Option (Fin m))

variable {m : ℕ}

/-- Syntax after replacing every coordinate by a fixed sine expression. -/
def PolynomialSubst {ι : Type} (F : ℕ → (ι → ℝ) → ℝ) : Prop :=
  ∀ {κ : Type} (g : ι → (κ → ℝ) → ℝ), (∀ i, Sine (fun _ => g i)) →
    Sine (fun e X => F e (fun i => g i X))

theorem PolynomialSubst.polyLip {ι : Type} [Fintype ι] {F : ℕ → (ι → ℝ) → ℝ}
    (h : PolynomialSubst F) : ∃ C, 0 < C ∧ ∃ d, PolyLip F C d :=
  (h (fun i X => X i) Sine.coord).growth

private theorem homogenize (P : MvPolynomial (Fin 2 ⊕ Fin m) ℤ) :
    ∃ (a : ℕ) (F : ℕ → (Coordinates m → ℝ) → ℝ), PolynomialSubst F ∧
      ∀ e k, F e (Penalty.lattice k) = π ^ a * (residual P e k : ℝ) := by
  let v (e : ℕ) (k : Option (Fin m) → ℕ) : Fin 2 ⊕ Fin m → ℤ :=
    Sum.elim (fun i => (![e,k none] i : ℤ)) (fun j => (k (some j) : ℤ))
  have hvar (i : Fin 2 ⊕ Fin m) :
      ∃ G : ℕ → (Coordinates m → ℝ) → ℝ, PolynomialSubst G ∧
        ∀ e k, G e (Penalty.lattice k) = π * (v e k i : ℝ) := by
    cases i with
    | inl i =>
      fin_cases i
      · exact ⟨fun e X => X none * e, fun _ h => (h none).mul .param,
          fun _ _ => by simp [v,Penalty.lattice]⟩
      · exact ⟨fun _ X => X (some none), fun _ h => h (some none),
          fun _ _ => by simp [v,Penalty.lattice]⟩
    | inr i =>
      exact ⟨fun _ X => X (some (some i)), fun _ h => h (some (some i)),
        fun _ _ => by simp [v,Penalty.lattice]⟩
  change ∃ (a : ℕ) (F : ℕ → (Coordinates m → ℝ) → ℝ), PolynomialSubst F ∧
      ∀ e k, F e (Penalty.lattice k) = π ^ a * (MvPolynomial.eval (v e k) P : ℝ)
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, fun _ _ => c, fun _ _ => .const c, fun _ _ => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨a,F,hF,hf⟩ := hP
    obtain ⟨b,G,hG,hg⟩ := hQ
    refine ⟨a+b,fun e X => F e X * X none ^ b + G e X * X none ^ a,?_,?_⟩
    · intro κ g h
      exact ((hF g h).mul ((h none).pow b)).add ((hG g h).mul ((h none).pow a))
    · intro e k
      dsimp only
      rw [hf,hg,map_add,Int.cast_add,pow_add,Penalty.lattice]
      ring
  | mul_X P i hP =>
    obtain ⟨a,F,hF,hf⟩ := hP
    obtain ⟨G,hG,hg⟩ := hvar i
    refine ⟨a+1,fun e X => F e X * G e X, fun g h => (hF g h).mul (hG g h),?_⟩
    intro e k
    dsimp only
    rw [hf,hg,map_mul,MvPolynomial.eval_X,Int.cast_mul,pow_succ]
    ring

/-- One extra factor of the scaling coordinate gives zero at the origin. -/
theorem residual_exists (P : MvPolynomial (Fin 2 ⊕ Fin m) ℤ) :
    ∃ (a : ℕ) (F : ℕ → (Coordinates m → ℝ) → ℝ), PolynomialSubst F ∧
      (∀ e, F e 0 = 0) ∧
      ∀ e k, F e (Penalty.lattice k) = π ^ a * (residual P e k : ℝ) := by
  obtain ⟨a,F,hF,hf⟩ := homogenize P
  refine ⟨a+1,fun e X => F e X * X none,fun g h => (hF g h).mul (h none),
    fun e => by simp,fun e k => ?_⟩
  dsimp only
  rw [hf,Penalty.lattice,pow_succ]
  ring

def surface (K d : ℕ) (F : ℕ → (Coordinates m → ℝ) → ℝ)
    (e : ℕ) (X : Coordinates m → ℝ) (y : ℝ) : ℝ :=
  value K d F e X + (y^2 - (lift X (some none))^2)^2

variable {K d : ℕ} {F : ℕ → (Coordinates m → ℝ) → ℝ} {e : ℕ}
  {X : Coordinates m → ℝ} {y : ℝ}

theorem surface_nonneg : 0 ≤ surface K d F e X y :=
  add_nonneg (nonneg K d F e X) (sq_nonneg _)

theorem surface_origin (hF : F e 0 = 0) : surface K d F e 0 0 = 9 := by
  have h : lift (0 : Coordinates m → ℝ) = 0 := by
    funext i
    cases i <;> simp [lift]
  norm_num [surface,value,h,hF]

theorem surface_hit {k : Option (Fin m) → ℕ} (h : F e (Penalty.lattice k) = 0) :
    surface K d F e (witness k) (π * k none) < 1 / 4 := by
  simp only [surface, value, lift_witness, h, sin_lattice, mul_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Finset.sum_const_zero,
    witness]
  simp [Penalty.lattice]
  nlinarith [pi_lt_d2, pi_gt_three]

private theorem round_label {n k : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hb : |abs y - π * n| ≤ 1/64) (ha : |u - π * k| ≤ 1/2)
    (hc : (y^2 - u^2)^2 ≤ 1) : n = k := by
  have hc' : |y^2 - u^2| ≤ 1 := abs_le_of_sq_le_sq (by simpa using hc) zero_le_one
  have h : |abs y - u| ≤ 1 := by
    rw [← sq_abs y] at hc'
    rw [abs_le] at hc' ⊢
    constructor
    · by_contra! h
      nlinarith [abs_nonneg y]
    · by_contra! h
      nlinarith [abs_nonneg y]
  rw [abs_le] at hb ha h
  rcases lt_trichotomy n k with hnk|hnk|hnk
  · have h' : (n : ℝ) + 1 ≤ k := by exact_mod_cast hnk
    linarith [mul_le_mul_of_nonneg_left h' pi_pos.le,pi_gt_three]
  · exact hnk
  · have h' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hnk
    linarith [mul_le_mul_of_nonneg_left h' pi_pos.le,pi_gt_three]

theorem surface_round {C : ℝ} (hc : 0 < C) (hl : PolyLip F C d)
    (hK : 2*C + 4 < (K : ℝ)) {n : ℕ} (hb : |abs y - π * n| ≤ 1/64)
    (h : surface K d F e X y ≤ 1) :
    ∃ k, |F e (Penalty.lattice k)| < 1 ∧ k none = n := by
  let B := weight K d e (lift X)
  have hb₀ : 4 ≤ B := by
    have : 4 ≤ (K : ℝ) := by linarith
    exact this.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (size_lower e _)))
  have hb' : 0 < B := by linarith
  have hv : value K d F e X ≤ 1 := (le_add_of_nonneg_right (sq_nonneg _)).trans h
  have hy : (y^2 - (lift X (some none))^2)^2 ≤ 1 :=
    (le_add_of_nonneg_left (nonneg K d F e X)).trans h
  have hs : 0 ≤ ∑ i, (B * sin (lift X i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  change (X none - 3)^2 + (B * F e (lift X))^2 + ∑ i, (B * sin (lift X i))^2 ≤ 1 at hv
  have hx : (X none - 3)^2 ≤ 1 := by linarith [sq_nonneg (B * F e (lift X))]
  have hf : (B * F e (lift X))^2 ≤ 1 := by linarith [sq_nonneg (X none - 3)]
  have hi (i : Coordinates m) : (B * sin (lift X i))^2 ≤ 1 := by
    have hs' : (B * sin (lift X i))^2 ≤ ∑ j, (B * sin (lift X j))^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (B * sin (lift X j))) (Finset.mem_univ _)
    linarith [sq_nonneg (B * F e (lift X)),sq_nonneg (X none - 3)]
  obtain ⟨k,hk⟩ := near_lattice X hb' hx hi
  refine ⟨k, small_at_lattice hc hl (by linarith) hf hk, Eq.symm ?_⟩
  have ht : ‖lift X - Penalty.lattice k‖ ≤ 1 / 2 :=
    hk.trans ((div_le_iff₀ hb').mpr (by linarith))
  have hu := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)).mp ht (some none)
  rw [Real.norm_eq_abs,Pi.sub_apply] at hu
  exact round_label (sq_nonneg (X (some none))) hb hu hy

end Plane.Score
