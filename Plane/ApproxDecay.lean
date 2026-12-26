import Plane.Approx
import Plane.Taylor

/-! # Effective derivative bounds from exponential decay -/
noncomputable section
namespace Plane.Approx

private theorem power_decay (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (1+t)^m * Real.exp (1-t) ≤ 9 * (m.factorial : ℝ) := by
  have hp := (div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)).mp
    (Real.pow_div_factorial_le_exp (1+t) (by positivity) m)
  calc
    _ ≤ Real.exp (1+t) * m.factorial * Real.exp (1-t) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = Real.exp 1 ^ 2 * m.factorial := by
      rw [mul_right_comm, ← Real.exp_add, show 1+t+(1-t) = (1:ℝ)+1 by ring,
        Real.exp_add, sq]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 2).trans (by norm_num)

private def bound (k : ℕ) (p : ℕ × ℕ × ℕ) : ℕ :=
  let n := p.2.2
  let m := k*n
  6^n * (2+p.1+p.2.1)^m * n.factorial * (9 * m.factorial)

private theorem bound_pr (k : ℕ) : Primrec (bound k) := by
  have hp : Primrec₂ (fun x n : ℕ => x^n) :=
    Primrec₂.unpaired.mp (Primrec.nat_iff.mpr Nat.Primrec.pow)
  have hr := Primrec.snd (α := ℕ) (β := ℕ × ℕ)
  have hn := Primrec.snd.comp hr
  have hm := Primrec.nat_mul.comp (.const k) hn
  have hh := Primrec.nat_add.comp (Primrec.nat_add.comp (.const 2) .fst)
    (Primrec.fst.comp hr)
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (hp.comp (.const 6) hn) (hp.comp hh hm))
      (Taylor.factorial_pr.comp hn))
    (Primrec.nat_mul.comp (.const 9) (Taylor.factorial_pr.comp hm))

theorem decay (k : ℕ) :
    ∃ B : ℕ × ℕ × ℕ → ℕ, Primrec B ∧ ∀ (e R n : ℕ) (t : ℝ), 0 ≤ t →
      (2 * Real.exp 1 / ((((2 + (e:ℝ) + R) * (1 + t)) ^ k)⁻¹))^n *
        n.factorial * Real.exp (1 - t) ≤ B (e,R,n) := by
  refine ⟨bound k,bound_pr k,fun e R n t ht => ?_⟩
  have hp : (2 * Real.exp 1)^n ≤ (6:ℝ)^n :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_three]) _
  simp only [bound]
  push_cast
  rw [div_inv_eq_mul,mul_pow,← pow_mul,mul_pow (2+(e:ℝ)+R) (1+t)]
  calc
    _ = ((2 * Real.exp 1)^n * (2 + (e:ℝ) + R)^(k*n) * n.factorial) *
        ((1+t)^(k*n) * Real.exp (1-t)) := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity))
        (by positivity))
      (power_decay (k*n) t ht) (by positivity) (by positivity)

theorem decay2 (k : ℕ) :
    ∃ B : ℕ × ℕ × ℕ → ℕ, Primrec B ∧ ∀ (e R n : ℕ) (t : ℝ), 0 ≤ t →
      2 * ((2 * Real.exp 1 / ((((2 + (e:ℝ) + R) * (1 + t)) ^ k)⁻¹))^n *
        n.factorial * Real.exp (1 - t)) ≤ B (e,R,n) := by
  obtain ⟨B,hB,h⟩ := decay k
  refine ⟨_,Primrec.nat_mul.comp (.const 2) hB,fun e R n t ht => ?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (h e R n t ht) (by positivity)

end Plane.Approx
