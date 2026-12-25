import Plane.OscEscape

/-! # The restoring force and the finite-crossing case -/

open Filter Topology Set Metric
open Plane.Evolution

namespace Plane.Oscillator

noncomputable def score (K : ℝ → ℝ) (x : ℝ) := x * (K (x^2) - 1)

noncomputable def force (q : ℝ → ℝ) (N : ℕ) (x : ℝ) :=
  x * damping x + x^(2*N+1) * damping (q x)

variable {f : Evolution ℂ} {K q : ℝ → ℝ} {N : ℕ}

@[simp] theorem score_zero (K : ℝ → ℝ) : score K 0 = 0 := by simp [score]

theorem score_odd (K : ℝ → ℝ) : Function.Odd (score K) := by
  intro x
  simp [score]

theorem score_continuous (h : Continuous K) : Continuous (score K) := by
  unfold score
  fun_prop

theorem force_odd (hq : Function.Odd q) (N : ℕ) : Function.Odd (force q N) := by
  intro x
  simp only [force,damping,hq x,neg_sq,(odd_two_mul_add_one N).neg_pow]
  ring1

theorem force_restoring (hq : Continuous q) (N : ℕ) : Restoring (force q N) := by
  constructor
  · unfold force
    have hd := damping_continuous
    fun_prop
  · simp [force]
  · intro x hx
    have h1 : 0 < x^2 * damping x :=
      mul_pos (sq_pos_of_ne_zero hx) (damping_pos _)
    have h2 := mul_nonneg (sq_nonneg (x^(N+1))) (damping_pos (q x)).le
    rw [← pow_mul] at h2
    unfold force
    have he : x * (x * damping x + x^(2*N+1) * damping (q x)) =
        x^2 * damping x + x^((N+1)*2) * damping (q x) := by
      rw [show (N+1)*2 = 2*N+1+1 by omega, pow_succ x (2*N+1)]
      ring
    rw [he]
    exact add_pos_of_pos_of_nonneg h1 h2

theorem force_deriv_zero (hq : DifferentiableAt ℝ q 0) (hN : 0 < N) :
    HasDerivAt (force q N) 1 0 := by
  have hd := (((hasDerivAt_id' (0:ℝ)).pow 2).neg.exp)
  have hq' := ((hq.hasDerivAt.pow 2).neg.exp)
  have hh := ((hasDerivAt_id' (0:ℝ)).mul hd).add
    (((hasDerivAt_id' (0:ℝ)).pow (2*N+1)).mul hq')
  convert hh using 1 <;> first | rfl | simp [zero_pow (show 2*N ≠ 0 by omega)]

theorem damping_polynomial (m : ℕ) :
    ∀ᶠ x in atTop, x^m * damping x ≤ Real.exp (-x) := by
  have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  filter_upwards [eventually_ge_atTop (2:ℝ),ht.eventually (gt_mem_nhds zero_lt_one)] with x hx hlt
  have hx0 : 0 ≤ x := by linarith
  have hd : damping x ≤ Real.exp (-x) * Real.exp (-x) := by
    rw [damping,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc
    _ ≤ x^m * (Real.exp (-x) * Real.exp (-x)) :=
      mul_le_mul_of_nonneg_left hd (pow_nonneg hx0 _)
    _ ≤ 1 * Real.exp (-x) := by rw [← mul_assoc]; gcongr
    _ = _ := one_mul _

theorem bounded_potential (hq : Continuous q) (N : ℕ)
    (h : ∀ᶠ x in atTop, x ≤ |q x|) :
    ∃ U : ℝ, ∀ x, 0 ≤ x → potential (force q N) x ≤ U := by
  apply primitive_upper (force_restoring hq N).continuous (C := 2) (by norm_num)
  filter_upwards [h,damping_polynomial 1,damping_polynomial (2*N+1),
    eventually_ge_atTop (0:ℝ)] with x hx h1 h2 hx0
  have hd : damping (q x) ≤ damping x := by
    unfold damping
    apply Real.exp_le_exp.mpr
    have hh := pow_le_pow_left₀ hx0 hx 2
    rw [sq_abs] at hh
    linarith
  rw [pow_one] at h1
  rw [force,two_mul (Real.exp _)]
  exact add_le_add h1 ((mul_le_mul_of_nonneg_left hd (pow_nonneg hx0 _)).trans h2)

theorem large_score (h : ∀ᶠ t in atTop, 2 < K t) :
    ∀ᶠ x in atTop, x ≤ |score K x| := by
  have ht : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  filter_upwards [ht.eventually h,eventually_ge_atTop (0:ℝ)] with x hx hx0
  apply le_trans _ (le_abs_self _)
  rw [score]
  exact le_mul_of_one_le_right hx0 (by linarith)

theorem Model.finite_case (h : Model f (force (score K) N)) (hk : Continuous K)
    (ht : ∀ᶠ t in atTop, 2 < K t) : ¬ f.GAS :=
  h.not_gas_of_bounded_potential (force_restoring (score_continuous hk) N)
    (bounded_potential (score_continuous hk) N (large_score ht))

end Plane.Oscillator
