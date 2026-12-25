import Plane.Taylor

/-! # Effective complex tails of the sparse rational program -/
noncomputable section
namespace Plane.Taylor
open Scalar Machine

def cutoff (R p : ℕ) := 2 * (2 * R) + p

theorem cutoff_pr : Primrec₂ cutoff :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp (.const 2) .fst)) .snd

theorem monomial {R p k : ℕ} (hk : cutoff R p ≤ k) {s : ℂ} (hs : ‖s‖ ≤ R) :
    ‖s^k / (k.factorial : ℂ)‖ ≤ 1 / (2:ℝ)^p := by
  have h : Real.exp (2 * (R:ℝ)) ≤ (2:ℝ)^(2*(2*R)) := by
    rw [pow_mul]
    have he : Real.exp (2 * (R:ℝ)) = Real.exp 1 ^ (2*R) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have hc : Real.exp (2 * (R:ℝ)) * 2^p ≤ (2:ℝ)^k :=
    (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^p)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hk)
  have hh := (Real.pow_div_factorial_le_exp (2 * R) (by positivity) k)
  rw [mul_pow,mul_div_assoc] at hh
  rw [norm_div,norm_pow,Complex.norm_natCast]
  have hp : 0 < (k.factorial:ℝ) := by positivity
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs k) hp.le).trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^k)
  rw [← mul_div_assoc _ 1, mul_one,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans hc

def trunc (e N : ℕ) (s : ℂ) := ∑ n ∈ Finset.range N, s^(n+1) / (code e n : ℂ)

theorem tail (e : ℕ) {R p N : ℕ} (h : cutoff R p ≤ N)
    {s : ℂ} (hs : ‖s‖ ≤ R) :
    ‖series e s - trunc e N s‖ ≤ 1 / (2:ℝ)^p := by
  by_cases he : Predicate e
  · obtain ⟨k,hk⟩ := (halts_iff_first e).mp he
    rw [on_first hk,trunc]
    by_cases hm : k ∈ Finset.range N
    · rw [Finset.sum_eq_single_of_mem k hm]
      · simp [code,hk]
      · exact fun n _ hn => by simp [code,show ¬ First e n from fun ht => hn (first_unique ht hk)]
    · rw [Finset.sum_eq_zero,sub_zero]
      · exact monomial (h.trans (Nat.le_succ_of_le (not_lt.mp (mt Finset.mem_range.mpr hm)))) hs
      · intro n hn
        simp [code,show ¬ First e n from fun ht => hm ((first_unique ht hk) ▸ hn)]
  · have hn : ∀ n, ¬ First e n := fun n h' => he ((halts_iff_first e).mpr ⟨n,h'⟩)
    simp [on_diverge he,trunc,code,hn]

end Plane.Taylor
