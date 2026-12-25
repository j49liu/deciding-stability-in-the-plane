import Plane.PoleGevrey

/-! # Extending a holomorphic formula by zero across an arbitrary closed set

The same inverse power of the scale fits inside the active region and
inside the holomorphic domain. At an inactive point this controls the
difference quotients of every derivative, even at corners and cusps.
-/
noncomputable section
namespace Plane.Patch
open Set Filter Topology Metric Pole Gevrey
open scoped ContDiff

def window (S : Set ℂ) (R : ℝ) := {z ∈ S | ‖z‖ ≤ R}

structure Estimate (S : Set ℂ) (G : Space → ℂ) (R : ℝ) where
  U : ℂ → ℝ
  k : ℕ
  d : ℕ
  c : ℝ
  pos : 0 < c
  large : ∀ x ∈ window S R, 2 ≤ U x
  inside : ∀ x ∈ window S R, ball x ((U x ^ k)⁻¹) ⊆ S
  hol : ∀ x ∈ window S R, ∀ w ∈ ball (embed x) ((U x ^ k)⁻¹),
    AnalyticAt ℂ G w ∧ ‖G w‖ ≤ U x ^ d * damping c (U x)

variable {S : Set ℂ} {G : Space → ℂ} {f : ℂ → ℂ} {R : ℝ} (a : Estimate S G R)
def C := 2 * Real.exp 1

theorem C_ge : 1 ≤ C := by
  unfold C
  linarith [Real.one_le_exp_iff.mpr (show (0:ℝ) ≤ 1 by norm_num)]

theorem C_pos : 0 < C := zero_lt_one.trans_le C_ge

theorem Estimate.eq (h : ∀ x ∈ S, f x = G (embed x)) {x : ℂ} (hx : x ∈ window S R)
    (a : Estimate S G R) : f =ᶠ[𝓝 x] G ∘ embed := by
  have hp : 0 < a.U x := by linarith [a.large x hx]
  filter_upwards [ball_mem_nhds x (show 0 < (a.U x^a.k)⁻¹ by positivity)] with y hy
  exact h _ (a.inside x hx hy)

theorem Estimate.derivatives (h : ∀ x ∈ S, f x = G (embed x))
    {x : ℂ} (hx : x ∈ window S R) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ C^(n+1) * (n.factorial:ℝ) *
       (a.U x)^(a.k*n+a.d) * damping a.c (a.U x) := by
  have hp : 0 < a.U x := by linarith [a.large x hx]
  have hr : 0 < (a.U x ^ a.k)⁻¹ := by positivity
  have hb : 0 < a.U x ^ a.d * damping a.c (a.U x) := by unfold damping; positivity
  rw [((a.eq h hx).iteratedFDeriv ℝ n).eq_of_nhds]
  have hh := real_bound (w := x) norm_embed hr hb
    (fun w hw => (a.hol x hx w hw).1) (fun w hw => (a.hol x hx w hw).2) n
  refine hh.trans ?_
  rw [div_inv_eq_mul,mul_pow,pow_add (a.U x) (a.k*n),pow_mul]
  change C^n * _ * _ * _ ≤ _
  rw [show C^n * (a.U x ^ a.k)^n * (n.factorial : ℝ) *
    (a.U x ^ a.d * damping a.c (a.U x)) =
    C^n * (n.factorial:ℝ) * ((a.U x^a.k)^n * a.U x^a.d) * damping a.c (a.U x) by ring]
  have := C_pos
  have : 0 < damping a.c (a.U x) := Real.exp_pos _
  gcongr
  · exact C_ge
  · omega

theorem Estimate.boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℂ → E} (hz : ∀ x ∉ S, p x = 0)
    {D : ℝ} (_hD : 0 ≤ D) {m : ℕ}
    (hb : ∀ y ∈ window S R, ‖p y‖ ≤ D * a.U y^m * damping a.c (a.U y))
    {x : ℂ} (hx : x ∉ S) (hr : ‖x‖ < R) : HasFDerivAt (𝕜 := ℝ) p 0 x := by
  rw [hasFDerivAt_iff_tendsto,Metric.tendsto_nhds]
  intro ε hε
  have ht := (flat_bound a.pos (a.k+m)).const_mul D
  rw [mul_zero] at ht
  obtain ⟨u,hu⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  let v := max 1 u
  have hv : 0 < v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [ball_mem_nhds x (show 0 < (v^a.k)⁻¹ by positivity),
    continuous_norm.continuousAt.eventually (gt_mem_nhds hr)] with y hy hy'
  rw [dist_zero_right,hz x hx,zero_apply,sub_zero,sub_zero,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖y-x‖⁻¹ * ‖p y‖)]
  by_cases hys : y ∈ S
  · have hw : y ∈ window S R := ⟨hys,le_of_lt hy'⟩
    have hp : 0 < a.U y := by linarith [a.large y hw]
    have hl : (a.U y^a.k)⁻¹ ≤ ‖y-x‖ := by
      by_contra! hh
      exact hx (a.inside y hw (by rwa [mem_ball,dist_comm,dist_eq_norm]))
    have huv : u ≤ a.U y := by
      by_contra! he
      have hle := pow_le_pow_left₀ hp.le (he.le.trans (le_max_right 1 u)) a.k
      rw [mem_ball,dist_eq_norm] at hy
      exact hy.not_ge ((inv_anti₀ (by positivity) hle).trans hl)
    refine lt_of_le_of_lt ?_ (hu _ huv)
    have hin := inv_anti₀ (by positivity) hl
    rw [inv_inv] at hin
    exact (mul_le_mul hin (hb _ hw) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · simpa [hz y hys] using hε


def Regular (f : ℂ → ℂ) := ContDiff ℝ ∞ f ∧ (∀ n, iteratedFDeriv ℝ n f 0 = 0) ∧ OnCompact f

theorem extension (h : ∀ x ∈ S, f x = G (embed x)) (hz : ∀ x ∉ S, f x = 0)
    (h0 : (0 : ℂ) ∉ S) (ha : ∀ R, 2 ≤ R → Nonempty (Estimate S G R)) :
    Regular f := by
  have outside (n : ℕ) (hn : ∀ x ∉ S, iteratedFDeriv ℝ n f x = 0) (x : ℂ) (hx : x ∉ S) :
      HasFDerivAt (𝕜 := ℝ) (iteratedFDeriv ℝ n f) 0 x := by
    obtain ⟨a⟩ := ha (‖x‖+2) (by linarith [norm_nonneg x])
    have := C_pos
    exact a.boundary hn (D := C^(n+1) * (n.factorial:ℝ)) (m := a.k*n+a.d)
      (by positivity) (fun _ hy => a.derivatives h hy n) hx (by linarith)
  have zero (n : ℕ) : ∀ x ∉ S, iteratedFDeriv ℝ n f x = 0 := by
    induction n with
    | zero =>
      intro x hx
      ext v
      rw [iteratedFDeriv_zero_apply,hz _ hx]
      rfl
    | succ n ih =>
      intro x hx
      ext v
      rw [iteratedFDeriv_succ_apply_left,(outside n ih x hx).fderiv]
      rfl
  refine ⟨contDiff_of_differentiable_iteratedFDeriv fun n _ x => ?_,fun n => zero n 0 h0,?_⟩
  · by_cases hx : x ∈ S
    · obtain ⟨a⟩ := ha (‖x‖+2) (by linarith [norm_nonneg x])
      have hw : x ∈ window S (‖x‖+2) := ⟨hx,by linarith⟩
      have hp : 0 < a.U x := by linarith [a.large x hw]
      have han := (a.hol x hw _ (mem_ball_self (by positivity))).1
      have hat : AnalyticAt ℝ (G ∘ embed) x := han.restrictScalars.comp (embed.analyticAt x)
      have hs : ContDiffAt ℝ ∞ f x := hat.contDiffAt.congr_of_eventuallyEq (a.eq h hw)
      exact hs.differentiableAt_iteratedFDeriv (by exact_mod_cast (ENat.natCast_lt_top n))
    · exact (outside n (zero n) x hx).differentiableAt
  · intro σ hσ K hK
    obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨a⟩ := ha (max 2 R) (le_max_left _ _)
    obtain ⟨A,hA,hb⟩ := Gevrey.all_orders a.pos C_pos hσ a.k a.d
    refine ⟨A,hA,fun n x hx => ?_⟩
    by_cases hs : x ∈ S
    · have hw : x ∈ window S (max 2 R) := ⟨hs,(hR x hx).trans (le_max_right _ _)⟩
      exact (a.derivatives h hw n).trans (hb n _ (by linarith [a.large x hw]))
    · rw [zero n _ hs,norm_zero]
      positivity

end Plane.Patch
