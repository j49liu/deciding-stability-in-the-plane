import Mathlib

/-!
# Cauchy bounds for a complex ball and its real slices

A Schwarz estimate costs twice the reciprocal radius at each step.
Using equal steps keeps the total loss within a fixed exponential
factor times the factorial, independently of dimension.
-/

namespace Plane.Gevrey
open Metric Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {z : E} {R B : ℝ}

private theorem cauchy_step (h : AnalyticOnNhd ℂ f (ball z R))
    (hb : ∀ w ∈ ball z R, ‖f w‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    (x : E) (hx : x ∈ ball z R) (hk : dist x z + k * δ ≤ R) :
    ‖iteratedFDeriv ℂ k f x‖ ≤ (2 / δ)^k * B := by
  induction k generalizing x with
  | zero => simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using hb x hx
  | succ k ih =>
    rw [Nat.cast_succ] at hk
    have hsub : ball x δ ⊆ ball z R := by
      intro y hy
      rw [mem_ball] at hy ⊢
      nlinarith [dist_triangle y x z,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hδ.le]
    have hi (y : E) (hy : y ∈ ball x δ) :
        ‖iteratedFDeriv ℂ k f y‖ ≤ (2 / δ)^k * B :=
      ih y (hsub hy) (by rw [mem_ball] at hy; nlinarith [dist_triangle y x z])
    have hd := (h.iteratedFDeriv_of_isOpen isOpen_ball k).differentiableOn.mono hsub
    rw [← norm_fderiv_iteratedFDeriv]
    refine le_trans (Complex.norm_fderiv_le_div_of_mapsTo_ball hd
      (R₂ := 2 * ((2 / δ)^k * B)) ?_ hδ) (by ring_nf; exact le_rfl)
    intro y hy
    rw [mem_closedBall,dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [hi y hy,hi x (mem_ball_self hδ)])

theorem complex_bound (hr : 0 < R) (hB : 0 < B)
    (h : AnalyticOnNhd ℂ f (ball z R)) (hb : ∀ w ∈ ball z R, ‖f w‖ ≤ B) (n : ℕ) :
    ‖iteratedFDeriv ℂ n f z‖ ≤ (2 * Real.exp 1 / R)^n * n.factorial * B := by
  by_cases hn : n = 0
  · subst n; simpa [norm_iteratedFDeriv_zero] using hb z (mem_ball_self hr)
  have hnp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs := cauchy_step h hb (div_pos hr hnp) n z (mem_ball_self hr)
    (by rw [dist_self,zero_add,mul_div_cancel₀ _ hnp.ne'])
  have hp : (n:ℝ)^n ≤ Real.exp 1 ^ n * n.factorial := by
    rw [← Real.exp_nat_mul,mul_one]
    exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ hnp.le _)
  calc
    _ ≤ (2 / (R / n))^n * B := hs
    _ = (2/R)^n * (n:ℝ)^n * B := by rw [← mul_pow,div_div_eq_mul_div]; ring
    _ ≤ (2/R)^n * (Real.exp 1 ^ n * n.factorial) * B := by gcongr
    _ = _ := by rw [show 2 * Real.exp 1 / R = (2/R) * Real.exp 1 by ring,mul_pow]; ring

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem real_bound {K : G →L[ℝ] E} {w : G} (hK : ‖K‖ ≤ 1) (hr : 0 < R) (hB : 0 < B)
    (h : AnalyticOnNhd ℂ f (ball (K w) R)) (hb : ∀ x ∈ ball (K w) R, ‖f x‖ ≤ B) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ K) w‖ ≤ (2 * Real.exp 1 / R)^n * n.factorial * B := by
  have hO : IsOpen (ball (K w) R) := isOpen_ball
  have hO' := hO.preimage K.continuous
  have hx : K w ∈ ball (K w) R := mem_ball_self hr
  have hd : ContDiffOn ℂ n f (ball (K w) R) := h.contDiffOn hO.uniqueDiffOn
  have hr' := K.iteratedFDerivWithin_comp_right (hd.restrict_scalars ℝ)
    hO.uniqueDiffOn hO'.uniqueDiffOn hx (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hO' (show w ∈ K ⁻¹' ball (K w) R from hx),
    iteratedFDerivWithin_of_isOpen n hO hx] at hr'
  have hc := (hd.contDiffAt (hO.mem_nhds hx)).restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  rw [hr',← hc,Function.comp_apply]
  refine le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
  rw [ContinuousMultilinearMap.norm_restrictScalars]
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (complex_bound hr hB h hb n)
  simpa using pow_le_one₀ (norm_nonneg K) hK (n := n)

end Plane.Gevrey
