import Mathlib

/-!
# The double exponential slowdown

The first derivative of exp(kx − exp x) is a linear combination of two members
of the same family. The recurrence gives a uniform integer bound on the
absolute value of every derivative.
-/

noncomputable section
namespace Plane.Escape
open Function Real
open scoped ContDiff

namespace DoubleExp

def term (k : ℕ) (x : ℝ) := exp (k*x - exp x)

def bound : ℕ → ℕ → ℕ
  | 0, k => k.factorial
  | n+1, k => k * bound n k + bound n (k+1)

theorem smooth (k : ℕ) : ContDiff ℝ ∞ (term k) := by
  unfold term
  fun_prop

theorem deriv_term (k : ℕ) :
    deriv (term k) = (fun x => (k:ℝ) * term k x) - term (k+1) := by
  funext x
  have h := (((hasDerivAt_id' x).const_mul (k:ℝ)).sub (Real.hasDerivAt_exp x)).exp
  have he : term (k+1) x = term k x * exp x := by
    rw [term,term,← Real.exp_add,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  rw [Pi.sub_apply,he,show deriv (term k) x = _ from h.deriv]
  simp only [term,Pi.sub_apply]
  ring

theorem term_bound (k : ℕ) (x : ℝ) : ‖term k x‖ ≤ (k.factorial:ℝ) := by
  rw [term,Real.norm_of_nonneg (exp_pos _).le,Real.exp_sub,Real.exp_nat_mul,
    div_le_iff₀ (exp_pos _),mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp _ (exp_pos x).le k)

theorem jet_bound (n k : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (term k) x‖ ≤ (bound n k:ℝ) := by
  induction n generalizing k with
  | zero => simpa only [iteratedDeriv_zero,bound] using term_bound k x
  | succ n ih =>
    have hs (j : ℕ) : ContDiffAt ℝ n (term j) x :=
      ((smooth j).of_le (by exact_mod_cast le_top)).contDiffAt
    rw [iteratedDeriv_succ',deriv_term,
      iteratedDeriv_sub (contDiffAt_const.mul (hs k)) (hs (k+1)),
      iteratedDeriv_const_mul _ (hs k),bound,Nat.cast_add,Nat.cast_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (k:ℝ))]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih k) (by positivity)) (ih (k+1))

theorem temperate (k : ℕ) : HasTemperateGrowth (term k) := by
  refine ⟨smooth k,fun n => ⟨0,bound n k,fun x => ?_⟩⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,pow_zero,mul_one]
  exact jet_bound n k x

end DoubleExp

theorem double_growth : HasTemperateGrowth (fun x : ℝ => exp (1 - exp x + x)) := by
  have h : (fun x : ℝ => exp (1 - exp x + x)) =
      (fun _ => exp 1) * DoubleExp.term 1 := by
    funext x
    rw [Pi.mul_apply,DoubleExp.term,← Real.exp_add,Nat.cast_one]
    congr 1
    ring
  rw [h]
  exact (HasTemperateGrowth.const (exp 1)).mul (DoubleExp.temperate 1)

end Plane.Escape
