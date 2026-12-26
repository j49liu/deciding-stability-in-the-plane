import Plane.BlowupLiftGraph

/-! # A limiting direction on one side of a line -/
noncomputable section
namespace Plane.BlowupLift
open Filter Set Topology

def Directed (z : ℝ → ℂ) :=
  ∃ w : ℂ, ‖w‖ = 1 ∧ Tendsto (fun t => NormedSpace.normalize (z t)) atTop (𝓝 w)

variable {z : ℝ → ℂ} {F : ℂ → ℂ} {a : ℝ → ℝ} {w : ℂ}

theorem Arc.ray (h : Arc F z a) (hn : ∀ᶠ t in atTop, (z t).re ≠ 0) :
    Evolution.RayTest (fun t => NormedSpace.normalize (z t)) := by
  intro w hw
  let c := w.im / w.re
  have hc := h.graph hn (g := fun r => c*r) (analyticAt_const.mul analyticAt_id) (mul_zero _)
  have hf : ∃ᶠ t in atTop, (z t).im - c*(z t).re = 0 := by
    apply (hw.and_eventually (h.regular.and hn)).mono
    rintro t ⟨ht,⟨hz,_⟩,hx⟩
    unfold c
    rw [← show NormedSpace.normalize (z t) = w from ht]
    have hy := norm_ne_zero_iff.mpr hz
    simp only [NormedSpace.normalize,Complex.smul_im,Complex.smul_re,smul_eq_mul]
    field_simp
    ring
  have he : ∀ᶠ t in atTop, (z t).im - c*(z t).re = 0 := by
    rcases hc with h|h|h
    · exact h
    · exact (hf (h.mono fun _ h => h.ne')).elim
    · exact (hf (h.mono fun _ h => h.ne)).elim
  let v := Complex.mk 1 c
  have hv : ∀ᶠ t in atTop, z t = (z t).re • v := by
    filter_upwards [he] with t ht
    apply Complex.ext
    · simp [v]
    · simpa [v,mul_comm] using sub_eq_zero.mp ht
  rcases strict h.cont_re hn with hp|hp
  · have eq : ∀ᶠ t in atTop, NormedSpace.normalize (z t) = NormedSpace.normalize v :=
      (hp.and hv).mono fun t ht => (congrArg NormedSpace.normalize ht.2).trans
        (NormedSpace.normalize_smul_of_pos ht.1 v)
    obtain ⟨s,hs,he⟩ := (hw.and_eventually eq).exists
    exact eq.mono fun t ht => ht.trans (he.symm.trans hs)
  · have eq : ∀ᶠ t in atTop, NormedSpace.normalize (z t) = -NormedSpace.normalize v :=
      (hp.and hv).mono fun t ht => (congrArg NormedSpace.normalize ht.2).trans
        (NormedSpace.normalize_smul_of_neg ht.1 v)
    obtain ⟨s,hs,he⟩ := (hw.and_eventually eq).exists
    exact eq.mono fun t ht => ht.trans (he.symm.trans hs)

/-- The arc may be defined arbitrarily before the start of the tail. -/
theorem Arc.direction (h : Arc F z a) (hn : ∀ᶠ t in atTop, (z t).re ≠ 0) : Directed z := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h.regular
  let p (t : ℝ) := max t T
  let g (t : ℝ) := NormedSpace.normalize (z (p t))
  have he : ∀ᶠ t in atTop, g t = NormedSpace.normalize (z t) :=
    (eventually_ge_atTop T).mono fun t ht => by simp [g,p,max_eq_left ht]
  have htest : Evolution.RayTest g := by
    intro v hv
    have hf := h.ray hn v ((hv.and_eventually he).mono fun t ht => ht.2.symm.trans ht.1)
    exact (he.and hf).mono fun _ ht => ht.1.trans ht.2
  have hg : ContinuousOn g (Ici 0) := by
    intro t _
    have hd := hT (p t) (le_max_right ..)
    have hc := hd.2.2.2.continuousAt.comp
      (show ContinuousAt p t from continuousAt_id.max continuousAt_const)
    exact ((hc.norm.inv₀ (norm_ne_zero_iff.mpr hd.1)).smul hc).continuousWithinAt
  obtain ⟨w,hw,ht⟩ := htest.converges hg
    (fun t _ => NormedSpace.norm_normalize (hT (p t) (le_max_right ..)).1)
  exact ⟨w,hw,ht.congr' he⟩

theorem slope (h : Tendsto (fun t => NormedSpace.normalize (z t)) atTop (𝓝 w)) (hw : w.re ≠ 0) :
    (∀ᶠ t in atTop, (z t).re ≠ 0) ∧
      Tendsto (fun t => (z t).im / (z t).re) atTop (𝓝 (w.im / w.re)) := by
  have hx := (Complex.continuous_re.continuousAt (x := w)).tendsto.comp h
  have hy := (Complex.continuous_im.continuousAt (x := w)).tendsto.comp h
  have hn : ∀ᶠ t in atTop, (z t).re ≠ 0 := by
    filter_upwards [hx.eventually_ne hw] with t ht he
    exact ht (by simp [NormedSpace.normalize,he])
  refine ⟨hn,(hy.div hx hw).congr' ?_⟩
  filter_upwards [hn] with t ht
  have hz : z t ≠ 0 := fun h => ht (by rw [h]; rfl)
  simpa [Function.comp_def,NormedSpace.normalize] using
    mul_div_mul_left (z t).im (z t).re (inv_ne_zero (norm_ne_zero_iff.mpr hz))

end Plane.BlowupLift
