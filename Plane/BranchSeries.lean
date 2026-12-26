import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp

/-! # Taylor series of real analytic germs at the origin -/
noncomputable section
namespace Plane.Branch
open Filter Topology

def jet (f : ℝ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => iteratedDeriv n f 0 / (n.factorial : ℝ))

theorem jet_coeff (f : ℝ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (jet f) = iteratedDeriv n f 0 / (n.factorial : ℝ) :=
  PowerSeries.coeff_mk n _

theorem jet_const (f : ℝ → ℝ) : PowerSeries.constantCoeff (jet f) = f 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, jet_coeff]
  simp

variable {f g : ℝ → ℝ}

theorem jet_congr (h : f =ᶠ[𝓝 0] g) : jet f = jet g := by
  apply PowerSeries.ext
  intro n
  rw [jet_coeff, jet_coeff, h.iteratedDeriv_eq n]

theorem jet_zero (h : AnalyticAt ℝ f 0) :
    jet f = 0 ↔ ∀ᶠ x in 𝓝 (0:ℝ), f x = 0 := by
  rw [← analyticOrderAt_eq_top, ENat.eq_top_iff_forall_ge]
  simp_rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h]
  constructor
  · intro hz m n _
    have hn := jet_coeff f n
    rw [hz, map_zero, eq_comm, div_eq_zero_iff] at hn
    exact hn.resolve_right (by positivity)
  · intro hz
    apply PowerSeries.ext
    intro n
    rw [jet_coeff, hz (n+1) n (Nat.lt_succ_self n), zero_div, map_zero]

theorem jet_add (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (fun x => f x + g x) = jet f + jet g := by
  apply PowerSeries.ext
  intro n
  rw [jet_coeff, map_add, jet_coeff, jet_coeff,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem jet_sub (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (fun x => f x - g x) = jet f - jet g := by
  apply PowerSeries.ext
  intro n
  rw [jet_coeff, map_sub, jet_coeff, jet_coeff,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem jet_mul (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (fun x => f x * g x) = jet f * jet g := by
  apply PowerSeries.ext
  intro n
  rw [jet_coeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, div_eq_mul_inv,
    Finset.sum_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (jet f) * PowerSeries.coeff j (jet g))]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [jet_coeff, jet_coeff, ← Nat.choose_mul_factorial_mul_factorial hin,
    Nat.cast_mul, Nat.cast_mul]
  have hc : 0 < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hin
  field_simp

theorem jet_deriv (_h : AnalyticAt ℝ f 0) :
    jet (deriv f) = PowerSeries.derivative (jet f) := by
  apply PowerSeries.ext
  intro n
  rw [jet_coeff, PowerSeries.coeff_derivative, jet_coeff, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem jet_one : jet (fun _ => 1) = 1 := by
  apply PowerSeries.ext
  intro n
  rw [jet_coeff, PowerSeries.coeff_one, iteratedDeriv_const]
  by_cases h : n = 0 <;> simp [h]

theorem jet_X : jet (fun x => x) = PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [jet_coeff, PowerSeries.coeff_X, iteratedDeriv_fun_id]
  by_cases h : n = 1
  · simp [h]
  simp [h]

theorem jet_pow (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    jet (fun x => f x ^ n) = jet f ^ n := by
  induction n with
  | zero => simpa using jet_one
  | succ n ih =>
    simp only [pow_succ]
    rw [jet_mul (hf.fun_pow n) hf, ih]

end Plane.Branch
