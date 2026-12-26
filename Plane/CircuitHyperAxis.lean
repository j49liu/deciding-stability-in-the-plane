import Plane.WeakPrimitive

/-! # Analytic linearization along the contracting axis of a saddle -/

noncomputable section
namespace Plane.Foliate.Circuit.Hyper
open Filter Topology Real Set

/-- The linearizing coordinate and its local inverse preserve the positive half-axis. -/
structure Linearizes (r h k : ℝ → ℝ) : Prop where
  analytic : AnalyticAt ℝ h 0
  zero : h 0 = 0
  tangent : deriv h 0 = 1
  positive : ∀ y, 0 < h y ↔ 0 < y
  inverse : AnalyticAt ℝ k 0
  origin : k 0 = 0
  left : ∀ᶠ y in 𝓝 (0:ℝ), k (h y) = y
  right : ∀ᶠ z in 𝓝 (0:ℝ), h (k z) = z
  equation : ∀ᶠ y in 𝓝 (0:ℝ), deriv h y * y * r y = r 0 * h y

variable {r h k : ℝ → ℝ}

/-- The quotient (r(0)/r(y) − 1)/y has a removable singularity.
Integrate its analytic extension and normalize the primitive at zero. -/
theorem correction (ha : AnalyticAt ℝ r 0) (hp : 0 < r 0) :
    ∃ b : ℝ → ℝ, AnalyticAt ℝ b 0 ∧ b 0 = 0 ∧
      ∀ᶠ y in 𝓝 (0:ℝ), (1 + y * deriv b y) * r y = r 0 := by
  have hd : AnalyticAt ℝ (fun y => r 0 / r y - 1) 0 :=
    (analyticAt_const.div ha hp.ne').sub analyticAt_const
  obtain ⟨u,hu,he⟩ := Weak.factor hd (by simp [hp.ne'])
  obtain ⟨b,hb,hz,hb'⟩ := Weak.primitive hu
  refine ⟨b,hb,hz,?_⟩
  filter_upwards [he,hb',ha.continuousAt.eventually_ne hp.ne'] with y hy he' hn
  rw [he'.deriv,← hy,add_sub_cancel,div_mul_cancel₀ _ hn]

theorem linearize (ha : AnalyticAt ℝ r 0) (hp : 0 < r 0) :
    ∃ h k, Linearizes r h k := by
  obtain ⟨b,hb,hb₀,hb'⟩ := correction ha hp
  let h := fun y => y * exp (b y)
  have hh : AnalyticAt ℝ h 0 := analyticAt_id.fun_mul hb.rexp
  have hz : h 0 = 0 := zero_mul _
  have hd (y : ℝ) (hy : AnalyticAt ℝ b y) :
      deriv h y = exp (b y) * (1 + y * deriv b y) := by
    have he := ((hasDerivAt_id' y).mul hy.differentiableAt.hasDerivAt.exp).deriv
    exact he.trans (by ring)
  have ht : deriv h 0 = 1 := by simp [hd 0 hb,hb₀]
  have hn : deriv h 0 ≠ 0 := ht.trans_ne one_ne_zero
  let k := hh.hasStrictDerivAt.localInverse _ _ _ hn
  have hl : ∀ᶠ y in 𝓝 (0:ℝ), k (h y) = y := hh.hasStrictDerivAt.eventually_left_inverse hn
  have hk : k 0 = 0 := by simpa only [hz] using hl.self_of_nhds
  refine ⟨h,k,hh,hz,ht,fun y => mul_pos_iff_of_pos_right (exp_pos _),
    hz ▸ hh.analyticAt_localInverse hn,hk,hl,?_,?_⟩
  · have hr : ∀ᶠ z in 𝓝 (h 0), h (k z) = z := hh.hasStrictDerivAt.eventually_right_inverse hn
    rwa [hz] at hr
  filter_upwards [hb',hb.eventually_analyticAt] with y he hy
  rw [hd y hy,← he]
  unfold h
  ring

theorem Linearizes.inverse_positive (he : Linearizes r h k) :
    ∀ᶠ z in 𝓝 (0:ℝ), 0 < k z ↔ 0 < z := by
  filter_upwards [he.right] with z hz
  rw [← he.positive (k z),hz]

theorem Linearizes.inverse_deriv (he : Linearizes r h k) :
    ∀ᶠ y in 𝓝 (0:ℝ), deriv k (h y) * deriv h y = 1 := by
  have ht : Tendsto h (𝓝 0) (𝓝 0) := by
    simpa only [he.zero] using he.analytic.continuousAt.tendsto
  filter_upwards [he.analytic.eventually_analyticAt,ht.eventually he.inverse.eventually_analyticAt,
    eventually_eventually_nhds.mpr he.left] with y hh hk hl
  have hd := hk.differentiableAt.hasDerivAt.comp y hh.differentiableAt.hasDerivAt
  exact hd.unique ((hasDerivAt_id' y).congr_of_eventuallyEq hl)

theorem Linearizes.inverse_tangent (he : Linearizes r h k) : deriv k 0 = 1 := by
  simpa only [he.zero,he.tangent,mul_one] using he.inverse_deriv.self_of_nhds

end Plane.Foliate.Circuit.Hyper
