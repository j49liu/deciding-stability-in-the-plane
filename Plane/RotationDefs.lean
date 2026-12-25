import Plane.FocusTube
import Plane.ReturnRotation

/-! # Analytic planar fields with a linear rotation -/

noncomputable section
namespace Plane.Return.Rotation
open Filter Set Topology Metric Real
open scoped ComplexConjugate

def reflect (F : ℂ → ℂ) (z : ℂ) := -conj (F (conj z))

structure Field (F : ℂ → ℂ) : Prop where
  lip : LocallyLipschitz F
  zero : F 0 = 0
  linear : HasFDerivAt F (Complex.I • ContinuousLinearMap.id ℝ ℂ) 0
  hol : ∃ g : ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ g 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), g (z.re,z.im) = (↑(F z).re,↑(F z).im)

@[simp] theorem reflect_twice (F : ℂ → ℂ) : reflect (reflect F) = F := by
  ext z
  simp [reflect]

variable {F : ℂ → ℂ}

theorem Field.reflected (h : Field F) : Field (reflect F) := by
  have hc : LocallyLipschitz (conj : ℂ → ℂ) := Complex.conjLIE.isometry.lipschitzWith.locallyLipschitz
  refine ⟨(hc.comp (h.lip.comp hc)).neg,by simp [reflect,h.zero],?_,?_⟩
  · have hd : HasFDerivAt (conj : ℂ → ℂ) Complex.conjCLE.toContinuousLinearMap 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
    have ht : HasFDerivAt F (Complex.I • ContinuousLinearMap.id ℝ ℂ) (conj (0 : ℂ)) := by simpa using h.linear
    have hf := ht.comp 0 hd
    convert! (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp 0 hf).neg using 1
    ext z
    simp
  · obtain ⟨g,hg,he⟩ := h.hol
    let k (z : ℂ × ℂ) := (z.1,-z.2)
    let l (z : ℂ × ℂ) := (-z.1,z.2)
    have hk : AnalyticAt ℂ k 0 := analyticAt_fst.prod analyticAt_snd.neg
    have hl : AnalyticAt ℂ l (g (k 0)) := analyticAt_fst.neg.prod analyticAt_snd
    have hg' : AnalyticAt ℂ g (k 0) := by simpa [k] using! hg
    refine ⟨l ∘ g ∘ k,hl.comp (f := g ∘ k) (hg'.comp hk),?_⟩
    have ht : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) :=
      by simpa using hc.continuous.continuousAt (x := 0) |>.tendsto
    filter_upwards [ht.eventually he] with z hz
    simp [reflect,Function.comp_def,k,l] at hz ⊢
    simp [hz]

/-- The quotient tends uniformly to the angular unit. -/
theorem Field.ratio_limit (h : Field F) :
    Tendsto (fun z => F z / z) (𝓝[≠] 0) (𝓝 Complex.I) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(h.linear.isLittleO.bound (half_pos hε)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hd hz
  have hn : z ≠ 0 := hz
  simp only [h.zero,sub_zero,smul_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul] at hd
  rw [dist_eq_norm,div_sub' hn,mul_comm z Complex.I,norm_div]
  exact (div_lt_iff₀ (norm_pos_iff.mpr hn)).mpr
    (hd.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (norm_pos_iff.mpr hn)))

abbrev XY := ℂ × ℂ

theorem factor {g : XY → XY} (ha : AnalyticAt ℂ g 0) (hz : g 0 = 0) :
    ∃ A : XY → XY →L[ℂ] XY, AnalyticAt ℂ A 0 ∧ ∀ᶠ z in 𝓝 0, g z = A z z := by
  obtain ⟨p,hp⟩ := ha
  have he : p.shift.unshift 0 = p := by
    funext n
    cases n with
    | zero =>
      apply ContinuousMultilinearMap.ext
      intro v
      rw [hp.coeff_zero,hz]
      simp [FormalMultilinearSeries.unshift]
    | succ n =>
      exact (continuousMultilinearCurryRightEquiv' ℂ n XY XY).symm_apply_apply (p (n+1))
  have hr : 0 < p.shift.radius := by
    rw [FormalMultilinearSeries.radius_shift]
    obtain ⟨r,hr⟩ := hp
    exact hr.r_pos.trans_le hr.r_le
  have hb := p.shift.hasFPowerSeriesOnBall hr
  have hf := (hb.unshift (z := 0)).hasFPowerSeriesAt
  rw [he] at hf
  refine ⟨_,hb.analyticAt,?_⟩
  filter_upwards [hf.eventually_hasSum,hp.eventually_hasSum] with z h₁ h₂
  simpa using h₂.unique h₁

end Plane.Return.Rotation
