import Plane.FlowDerivative
import Plane.Orbit

/-! # Vertical motion beside a stationary axis -/

noncomputable section
namespace Plane.Sector.Example
open Complex Filter Topology

def field (z : ℂ) : ℂ := z.re ^ 2 • I

def up (_ : ℂ) : ℂ := I

theorem divide {z : ℂ} (hz : z.re ≠ 0) :
    0 < z.re ^ 2 ∧ field z = z.re ^ 2 • up z := ⟨sq_pos_of_ne_zero hz,rfl⟩

theorem stationary (z : ℂ) : field z = 0 ↔ z.re = 0 := by
  simp [field]

private theorem same_re (z : ℂ) (t : ℝ) :
    (z + t • field z).re = z.re := by
  simp only [field,add_re,smul_re,I_re,smul_zero,add_zero]

private theorem conserved (z : ℂ) (t : ℝ) :
    field (z + t • field z) = field z := by rw [field,same_re]; rfl

def flow : Evolution ℂ where
  run z t := z + t • field z
  live _ _ := True
  initial _ := trivial
  start _ := by simp
  origin _ _ := trivial
  fixed _ _ := by simp [field]
  domain := isOpen_univ
  continuous := by unfold field; fun_prop
  existence _ _ _ _ _ := by simp
  evolve z s t _ _ _ := by rw [conserved,add_smul,add_assoc]
  continuation _ _ _ _ _ := trivial

theorem solves : flow.Solves field := by
  intro z t _ _
  change HasDerivAt (fun s => z + s • field z) (field (z + t • field z)) t
  rw [conserved]
  simpa using ((hasDerivAt_id' t).smul_const (field z)).const_add z

theorem realizes : ODE.Realizes flow field := by
  have h (z : ℂ) : ODE.Solves field z (flow.run z) :=
    ⟨flow.start z,fun t ht => (solves z t ht trivial).hasDerivWithinAt⟩
  have hc : ContDiff ℝ 1 field := (Complex.reCLM.contDiff.pow 2).smul contDiff_const
  exact ⟨fun z _ => h z,fun z _ hg _ ht => ⟨trivial,(h z).unique hg hc.locallyLipschitz ht⟩⟩

/-- Every backward tail approaching zero lies on the stationary axis. -/
theorem no_connection {z : ℂ} (h : flow.BackwardTail z) : z = 0 := by
  obtain ⟨y,hy,ht,he⟩ := h
  have hr (t : ℝ) (ht : 0 ≤ t) : (y t).re = z.re := by
    simpa only [flow,same_re,hy] using congrArg Complex.re (he 0 t le_rfl ht).2
  have hz : z.re = 0 := by
    have hu : Tendsto (fun _ : ℝ => z.re) atTop (𝓝 (0 : ℂ).re) :=
      ((Complex.continuous_re.tendsto _).comp ht).congr'
        ((eventually_ge_atTop 0).mono hr)
    exact tendsto_nhds_unique tendsto_const_nhds hu
  have hu : Tendsto (fun _ : ℝ => z) atTop (𝓝 0) :=
    ht.congr' ((eventually_ge_atTop 0).mono fun t ht' => by
      simpa [flow,(stationary _).mpr ((hr t ht').trans hz),hy] using (he 0 t le_rfl ht').2)
  exact tendsto_nhds_unique tendsto_const_nhds hu

/-- The divided field carries the origin up the stationary axis. -/
theorem axis : ODE.Solves up 0 (fun t => t • I) := by
  refine ⟨by simp,fun t _ => ?_⟩
  exact (show HasDerivAt (fun s : ℝ => s • I) I t by
    simpa using (hasDerivAt_id' t).smul_const I).hasDerivWithinAt

/-- On either side, changing time gives exactly the translated axis orbit. -/
theorem segment {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    flow.run x (t / x^2) = (x : ℂ) + t • I := by
  simp only [flow,field,ofReal_re,smul_smul,div_mul_cancel₀ _ (pow_ne_zero 2 hx)]

theorem unstable : ¬ flow.LS := by
  intro hs
  obtain ⟨δ,hδ,h⟩ := hs 1 zero_lt_one
  have hp := half_pos hδ
  have hx : ‖((δ / 2 : ℝ) : ℂ)‖ < δ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact half_lt_self hδ
  have hy := (h _ hx (1 / (δ / 2)^2) (by positivity)).2
  rw [segment hp.ne',one_smul] at hy
  have hle := Complex.im_le_norm (((δ / 2 : ℝ) : ℂ) + I)
  simp only [add_im,ofReal_im,I_im,zero_add] at hle
  exact hy.not_ge hle

theorem unstable_field : ¬ ODE.LS field := unstable ∘ realizes.ls.mpr

end Plane.Sector.Example
