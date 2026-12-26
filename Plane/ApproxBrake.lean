import Plane.ApproxTube
import Plane.ApproxDecay

/-!
# Exponential damping on a complex tube

In a quarter disk the real part of the inner exponential is at least
the real part of its argument. The outer exponential therefore absorbs
every polynomial cost of the shrinking radius.
-/
noncomputable section
namespace Plane.Approx

theorem brake_re {w : ℂ} {t : ℝ} (ht : 0 ≤ t) (hw : ‖w - (t:ℂ)‖ ≤ 1/4) :
    t - 1/4 ≤ (Complex.exp w).re := by
  have hr := (Complex.abs_re_le_norm _).trans hw
  have hi := (Complex.abs_im_le_norm _).trans hw
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hr hi
  have hc : 1/2 ≤ Real.cos w.im := by
    have h := abs_le.mp hi
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := w.im),h.1,h.2]
  have he : 2*w.re ≤ Real.exp w.re := by
    have hu : 0 ≤ w.re/2 + 1 := by linarith [(abs_le.mp hr).1]
    have hp := pow_le_pow_left₀ hu (Real.add_one_le_exp (w.re/2)) 2
    rw [sq (Real.exp _),← Real.exp_add,add_halves] at hp
    nlinarith [sq_nonneg (w.re/2-1)]
  have hb : w.re ≤ (Complex.exp w).re := by
    rw [Complex.exp_re]
    linarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos w.re).le]
  linarith [(abs_le.mp hr).1]

theorem brake {w : ℂ} {t : ℝ} (ht : 0 ≤ t) (hw : ‖w - (t:ℂ)‖ ≤ 1/4) :
    ‖Complex.exp (1 - Complex.exp w)‖ ≤ 9 * Real.exp (1-t) := by
  rw [Complex.norm_exp,Complex.sub_re,Complex.one_re]
  calc
    _ ≤ Real.exp (1+(1-t)) := Real.exp_le_exp.mpr (by linarith [brake_re ht hw])
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) (Real.exp_pos _).le

private theorem shift_bound (m k n : ℕ) {U t : ℝ} (hu : 1 ≤ U) :
    (2 * Real.exp 1 / ((U ^ m)⁻¹))^n * n.factorial * (9 * Real.exp (1-t) * U ^ k) ≤
      9 * ((2 * Real.exp 1 / ((U ^ (m+k))⁻¹))^(n+1) *
        (n+1).factorial * Real.exp (1-t)) := by
  have hu₀ : 0 ≤ U := zero_le_one.trans hu
  have hp : 1 ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hm : m*n+k ≤ (m+k)*(n+1) := by rw [Nat.mul_succ,Nat.add_mul]; omega
  have hn : (n.factorial:ℝ) ≤ (n+1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  rw [div_inv_eq_mul,div_inv_eq_mul,mul_pow,mul_pow (2 * Real.exp 1) (U^(m+k)),
    ← pow_mul,← pow_mul U (m+k)]
  calc
    _ = 9 * ((2 * Real.exp 1)^n * U^(m*n+k) * n.factorial * Real.exp (1-t)) := by
      rw [pow_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul _ hn (by positivity) (by positivity)
      exact mul_le_mul (pow_le_pow_right₀ hp (Nat.le_succ n)) (pow_le_pow_right₀ hu hm)
        (by positivity) (by positivity)

theorem brake_bound (m k : ℕ) :
    ∃ B : ℕ × ℕ × ℕ → ℕ, Primrec B ∧ ∀ (e R n : ℕ) (t : ℝ), 0 ≤ t →
      let U := (2 + (e:ℝ) + R) * (1 + t)
      (2 * Real.exp 1 / ((U ^ m)⁻¹))^n * n.factorial * (9 * Real.exp (1-t) * U ^ k) ≤
        B (e,R,n) := by
  obtain ⟨B,hB,hh⟩ := decay (m+k)
  have hs : Primrec (fun q : ℕ × ℕ × ℕ => (q.1,q.2.1,q.2.2+1)) :=
    Primrec.fst.pair ((Primrec.fst.comp .snd).pair (Primrec.succ.comp (Primrec.snd.comp .snd)))
  refine ⟨_,Primrec.nat_mul.comp (.const 9) (hB.comp hs),fun e R n t ht => ?_⟩
  have hu : 1 ≤ (2 + (e:ℝ) + R) * (1+t) :=
    one_le_mul_of_one_le_of_one_le
      (by linarith [Nat.cast_nonneg (α := ℝ) e,Nat.cast_nonneg (α := ℝ) R]) (by linarith)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (shift_bound m k n hu (t := t)).trans
    (mul_le_mul_of_nonneg_left (hh e R (n+1) t ht) (by norm_num))

end Plane.Approx
