import Plane.CircuitHyperAxis

/-! # The transformed kernel at a corner with two nonzero eigenvalues

The field is written on ℂ with real coordinates. The kernel is a function
on ℝ × ℝ so it can be passed directly to the damped endpoint model.
-/

noncomputable section
namespace Plane.Foliate.Circuit.Hyper
open Filter Topology Complex

def change (h : ℝ → ℝ) (w : ℂ) := (w.re,h w.im)

def inverse (k : ℝ → ℝ) (p : ℝ × ℝ) : ℂ := ⟨p.1,k p.2⟩

def vertical (a : ℂ → ℝ) (y : ℝ) := a ⟨0,y⟩

def field (a : ℂ → ℝ) (w : ℂ) : ℂ := ⟨w.re,-a w * w.im⟩

/-- In the new coordinates the logarithmic rate is a quotient by a unit. -/
def rate (a : ℂ → ℝ) (k : ℝ → ℝ) (p : ℝ × ℝ) :=
  a 0 * a (inverse k p) / vertical a (k p.2)

def kernel (a : ℂ → ℝ) (k : ℝ → ℝ) (p : ℝ × ℝ) :=
  -rate a k p * p.2

structure Normal (a : ℂ → ℝ) (h k : ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop
    extends Linearizes (vertical a) h k where
  positive_rate : 0 < a 0
  rate_analytic : AnalyticAt ℝ (rate a k) 0
  kernel_analytic : AnalyticAt ℝ f 0
  axis : ∀ᶠ z in 𝓝 (0:ℝ), f (0,z) = -a 0 * z
  damping : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), a 0 / 2 < rate a k p ∧ f p = -rate a k p * p.2
  velocity : ∀ᶠ w in 𝓝 (0:ℂ), f (change h w) = deriv h w.im * (-a w * w.im)

variable {a : ℂ → ℝ} {h k : ℝ → ℝ} {f : ℝ × ℝ → ℝ}

theorem change_analytic (hh : AnalyticAt ℝ h 0) : AnalyticAt ℝ (change h) 0 :=
  (reCLM.analyticAt _).prod (hh.comp_of_eq (imCLM.analyticAt _) rfl)

theorem inverse_analytic (hk : AnalyticAt ℝ k 0) : AnalyticAt ℝ (inverse k) 0 :=
  (equivRealProdCLM.symm.analyticAt _).comp
    (analyticAt_fst.prod (hk.comp_of_eq analyticAt_snd rfl))

theorem vertical_analytic (ha : AnalyticAt ℝ a 0) : AnalyticAt ℝ (vertical a) 0 := by
  have hv : AnalyticAt ℝ (fun y : ℝ => Complex.mk 0 y) 0 :=
    (equivRealProdCLM.symm.analyticAt _).comp (analyticAt_const.prod analyticAt_id)
  exact ha.comp_of_eq hv rfl

/-- The normalization is constructed before the entrance and exit sections
are chosen. The linear part on the incoming edge is exact. -/
theorem normalize (ha : AnalyticAt ℝ a 0) (hp : 0 < a 0) :
    ∃ h k, Normal a h k (kernel a k) := by
  have hv := vertical_analytic ha
  obtain ⟨h,k,he⟩ := linearize hv hp
  have hz : inverse k 0 = 0 := Complex.ext rfl he.origin
  have hk : Tendsto k (𝓝 0) (𝓝 0) := by
    simpa only [he.origin] using he.inverse.continuousAt.tendsto
  have ht : AnalyticAt ℝ (rate a k) 0 :=
    (analyticAt_const.fun_mul (ha.comp_of_eq (inverse_analytic he.inverse) hz)).div
      (hv.comp_of_eq (he.inverse.comp_of_eq analyticAt_snd rfl) he.origin)
      (show vertical a (k 0) ≠ 0 by rw [he.origin]; exact hp.ne')
  have hr : rate a k 0 = a 0 := by
    change a 0 * a (inverse k 0) / vertical a (k 0) = a 0
    rw [hz,he.origin]
    exact mul_div_cancel_right₀ _ hp.ne'
  have hn : ∀ᶠ y in 𝓝 (0:ℝ), vertical a y ≠ 0 := hv.continuousAt.eventually_ne hp.ne'
  refine ⟨h,k,he,hp,ht,ht.neg.fun_mul analyticAt_snd,?_,?_,?_⟩
  · filter_upwards [hk.eventually hn] with z hz'
    change -(a 0 * vertical a (k z) / vertical a (k z)) * z = _
    rw [mul_div_cancel_right₀ _ hz']
  · have hl : a 0 / 2 < rate a k 0 := by rw [hr]; exact half_lt_self hp
    filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hl)] with p hp' using ⟨hp',rfl⟩
  have hi : Tendsto Complex.im (𝓝 0) (𝓝 0) := continuous_im.continuousAt
  filter_upwards [hi.eventually he.left,hi.eventually he.equation,hi.eventually hn]
    with w hw hw' hn'
  have hu : inverse k (change h w) = w := Complex.ext rfl hw
  change -(a 0 * a (inverse k (change h w)) / vertical a (k (h w.im))) * h w.im = _
  rw [hu,hw]
  change deriv h w.im * w.im * vertical a w.im = a 0 * h w.im at hw'
  field_simp
  linear_combination a w * hw'

theorem Normal.forward (he : Normal a h k f) :
    ∀ᶠ w in 𝓝 (0:ℂ), inverse k (change h w) = w ∧
      fderiv ℝ (change h) w (field a w) = (w.re,f (change h w)) := by
  have hi : Tendsto Complex.im (𝓝 0) (𝓝 0) := continuous_im.continuousAt
  filter_upwards [hi.eventually he.left,hi.eventually he.analytic.eventually_analyticAt,
    he.velocity] with w hl ha hv
  have hd := ((reCLM.hasFDerivAt (x := w)).prodMk
    (ha.differentiableAt.hasDerivAt.comp_hasFDerivAt w imCLM.hasFDerivAt)).fderiv
  refine ⟨Complex.ext rfl hl,?_⟩
  change fderiv ℝ (fun z => (reCLM z,(h ∘ Complex.im) z)) w (field a w) = _
  rw [hd,hv]
  rfl

theorem Normal.backward (he : Normal a h k f) :
    ∀ᶠ p in 𝓝 (0:ℝ × ℝ), change h (inverse k p) = p ∧
      fderiv ℝ (inverse k) p (p.1,f p) = field a (inverse k p) := by
  have hz : inverse k 0 = 0 := Complex.ext rfl he.origin
  have ht : Tendsto (inverse k) (𝓝 0) (𝓝 0) := by
    simpa only [hz] using (inverse_analytic he.inverse).continuousAt.tendsto
  have hs : Tendsto (@Prod.snd ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_snd
  have hk : Tendsto k (𝓝 0) (𝓝 0) := by
    simpa only [he.origin] using he.inverse.continuousAt.tendsto
  filter_upwards [hs.eventually he.right,ht.eventually he.velocity,
    hs.eventually he.inverse.eventually_analyticAt,(hk.comp hs).eventually he.inverse_deriv]
    with p hr hv ha hd
  have hp : change h (inverse k p) = p := Prod.ext rfl hr
  have hder := (equivRealProdCLM.symm.hasFDerivAt.comp p
    (hasFDerivAt_fst.prodMk (ha.differentiableAt.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd))).fderiv
  refine ⟨hp,?_⟩
  rw [hp] at hv
  change deriv k (h (k p.2)) * deriv h (k p.2) = 1 at hd
  rw [hr] at hd
  rw [show fderiv ℝ (inverse k) p = _ from hder]
  refine Complex.ext rfl ?_
  change deriv k p.2 * f p = -a (inverse k p) * k p.2
  rw [hv,← mul_assoc]
  change deriv k p.2 * deriv h (k p.2) * _ = _
  rw [hd,one_mul]
  rfl

end Plane.Foliate.Circuit.Hyper
