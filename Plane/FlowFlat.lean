import Plane.FlowGevrey

/-!
# Smooth zero extension at the inverted pole

For a punctured neighborhood the derivative bounds dominate the
difference quotients directly, since U dominates the reciprocal
distance. This gives smoothness and vanishing of every derivative at
the pole without a separate mean-value argument.
-/

open Set Filter Topology
open scoped ContDiff

namespace Plane.Gevrey

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem derivative_zero {f : E → F} (h0 : f 0 = 0)
    {U : E → ℝ} (hu : ∀ᶠ x in 𝓝[≠] 0, ‖x‖⁻¹ ≤ U x)
    {C c : ℝ} {m : ℕ} (hc : 0 < c)
    (hb : ∀ᶠ x in 𝓝[≠] 0, ‖f x‖ ≤ C * U x^m * damping c (U x)) :
    HasFDerivAt f (0 : E →L[ℝ] F) 0 := by
  have ht : Tendsto U (𝓝[≠] 0) atTop :=
    tendsto_atTop_mono' _ hu (tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
  let D (x : E) := ‖x‖⁻¹ * ‖f x‖
  have hd : Tendsto D (𝓝[≠] 0) (𝓝 0) := by
    refine vanishes_at_boundary (m := m+1) (C := C) hc ht ?_
    filter_upwards [hu,hb] with x hx hx'
    unfold D
    rw [abs_of_nonneg (by positivity),pow_succ]
    refine (mul_le_mul hx hx' (norm_nonneg _) ((by positivity : 0 ≤ ‖x‖⁻¹).trans hx)).trans ?_
    exact le_of_eq (by ring)
  have hc' : ContinuousAt D 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simpa [D] using hd
  rw [hasFDerivAt_iff_tendsto]
  simpa [D,h0] using hc'.tendsto

theorem smooth_flat {f : E → F} (h0 : f 0 = 0)
    (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
    {U : E → ℝ} (hu : ∀ᶠ x in 𝓝[≠] 0, ‖x‖⁻¹ ≤ U x)
    (hb : ∀ n, ∃ (C c : ℝ) (m : ℕ), 0 < c ∧
      ∀ᶠ x in 𝓝[≠] 0, ‖iteratedFDeriv ℝ n f x‖ ≤ C * U x^m * damping c (U x)) :
    ContDiff ℝ ∞ f ∧ ∀ n, iteratedFDeriv ℝ n f 0 = 0 := by
  have hd (n : ℕ) (hz : iteratedFDeriv ℝ n f 0 = 0) :
      HasFDerivAt (𝕜 := ℝ) (iteratedFDeriv ℝ n f) 0 0 := by
    obtain ⟨C,c,m,hc,hb'⟩ := hb n
    exact derivative_zero hz hu hc hb'
  have hz (n : ℕ) : iteratedFDeriv ℝ n f 0 = 0 := by
    induction n with
    | zero =>
      ext v
      rw [iteratedFDeriv_zero_apply,h0]
      rfl
    | succ n ih =>
      ext v
      rw [iteratedFDeriv_succ_apply_left,(hd n ih).fderiv]
      rfl
  refine ⟨contDiff_of_differentiable_iteratedFDeriv (fun n _ x => ?_),hz⟩
  by_cases hx : x = 0
  · subst x
    exact (hd n (hz n)).differentiableAt
  · exact (hs _ hx).differentiableAt_iteratedFDeriv (by exact_mod_cast (ENat.natCast_lt_top n))


/-- At the inverted pole one may take U = 1 + 1/‖x‖². A Cauchy
estimate on one punctured ball suffices for both the extension and
the uniform Gevrey bounds on the entire ball. -/
theorem inverted_pole {f : E → F} (h0 : f 0 = 0)
    (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
    {R c C : ℝ} {L d : ℕ} (hR : 0 < R) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ n x, ‖x‖ < R → x ≠ 0 →
      ‖iteratedFDeriv ℝ n f x‖ ≤ C^(n+1) * (n.factorial : ℝ) *
        (1+(‖x‖⁻¹)^2)^(L*n+d) * damping c (1+(‖x‖⁻¹)^2)) :
    ContDiff ℝ ∞ f ∧ (∀ n, iteratedFDeriv ℝ n f 0 = 0) ∧
    ∀ σ : ℝ, 1 < σ → ∃ A : ℝ, 0 < A ∧ ∀ n x, ‖x‖ < R →
      ‖iteratedFDeriv ℝ n f x‖ ≤ A^(n+1) * (n.factorial : ℝ)^σ := by
  let U (x : E) : ℝ := 1+(‖x‖⁻¹)^2
  have hu : ∀ᶠ x in 𝓝[≠] (0:E), ‖x‖⁻¹ ≤ U x :=
    Eventually.of_forall fun x => by unfold U; nlinarith [sq_nonneg (‖x‖⁻¹-1)]
  have hb : ∀ᶠ x in 𝓝[≠] (0:E), ‖x‖ < R ∧ x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:E) hR)] with x hx hx'
    exact ⟨mem_ball_zero_iff.mp hx',hx⟩
  obtain ⟨hsm,hz⟩ := smooth_flat h0 hs hu fun n =>
    ⟨_,c,L*n+d,hc,hb.mono fun x hx => h n x hx.1 hx.2⟩
  refine ⟨hsm,hz,fun σ hσ => ?_⟩
  obtain ⟨A,hA,hb⟩ := all_orders hc hC hσ L d
  refine ⟨A,hA,fun n x hx => ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0,hz,norm_zero]
    positivity
  · exact (h n x hx hx0).trans (hb n (U x) (le_add_of_nonneg_right (sq_nonneg _)))

end Plane.Gevrey
