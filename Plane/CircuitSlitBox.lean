import Plane.CircuitSlitLabel
import Plane.HitAnalyticShort

/-! # Local sections of the flow at a regular point

We project nearby points to a transverse line a short positive time
ahead. The projection kills the vector field, so its differential
also kills the derivative of every tangent path, with no continuity
assumption on the scalar multiplier.
-/

noncomputable section
namespace Plane.Foliate.Circuit
open Set Filter Topology Evolution Monodromy
open scoped ContDiff

variable {f : Evolution ℂ} {F : ℂ → ℂ} {x v : ℂ} {T : ℝ}

private theorem section_time (hd : f.Solves F) (ht : 0 < T) (hl : f.live x T)
    (ha : AnalyticAt ℝ (Hit.trace f) (x,T)) (hn : F (f.run x T) ≠ 0) :
    ∃ (G : ℂ → ℝ) (τ : ℂ → ℝ), AnalyticAt ℝ τ x ∧ τ x = T ∧
      ∀ᶠ p : ℂ × ℝ in 𝓝 (x,T), G (f.run p.1 p.2) = G (f.run x T) ↔ τ p.1 = p.2 := by
  let G := innerSL ℝ (F (f.run x T))
  let H := G ∘ Hit.trace f
  let d := G (F (f.run x T))
  have hn' : d ≠ 0 := by
    change inner ℝ (F (f.run x T)) (F (f.run x T)) ≠ 0
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
  have hc : ContDiffAt ℝ ω H (x,T) := ((G.analyticAt _).comp ha).contDiffAt
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hv : HasFDerivAt (fun u : ℝ => (x,u)) (.inr ℝ ℂ ℝ) T :=
    (hasFDerivAt_const x T).prodMk (hasFDerivAt_id T)
  have hg := (hc.differentiableAt (by simp)).hasFDerivAt.comp T hv
  have hder : HasDerivAt (fun u => H (x,u)) d T :=
    G.hasFDerivAt.comp_hasDerivAt T (hd x T ht.le hl)
  have hright : (fderiv ℝ H (x,T) ∘L .inr ℝ ℂ ℝ).IsInvertible := by
    let e : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfUnit (Units.mk0 d hn')).toContinuousLinearEquiv
    refine ⟨e,Eq.trans ?_ (hder.hasFDerivAt.unique hg)⟩
    apply ContinuousLinearMap.ext
    intro u
    exact mul_comm d u
  exact ⟨G,hc.implicitFunction hω hright,(hc.contDiffAt_implicitFunction hω hright).analyticAt,
    hc.implicitFunction_apply_self hω hright,
    hc.eventually_apply_eq_iff_implicitFunction hω hright⟩

private theorem derivative_zero {H : ℂ → ℂ} (hd : f.Solves F)
    (ha : DifferentiableAt ℝ H x)
    (he : ∀ᶠ t in 𝓝[≥] (0:ℝ), H (f.run x t) = H x) :
    fderiv ℝ H x (F x) = 0 := by
  have h' := hd x 0 le_rfl (f.initial x)
  rw [f.start] at h'
  have hh : HasDerivAt (H ∘ f.run x) (fderiv ℝ H x (F x)) 0 := by
    have h := ha.hasFDerivAt
    rw [← f.start x] at h
    simpa only [f.start] using h.comp_hasDerivAt 0 h'
  have h₁ : HasDerivWithinAt (H ∘ f.run x) 0 (Ici 0) 0 :=
    (hasDerivAt_const (0:ℝ) (H x)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem he (mem_Ici.mpr le_rfl)
  exact (hh.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (h₁.derivWithin (uniqueDiffWithinAt_Ici _))

private theorem projection (hd : f.Solves F) (ha : AnalyticAt ℝ F x)
    (hn : F x ≠ 0) (hv : ‖v‖ = 1) (hx : slit v x) :
    ∃ H : ℂ → ℂ, ∀ᶠ w in 𝓝 x, label f v w = label f v (H w) ∧
      DifferentiableAt ℝ H w ∧ fderiv ℝ H w (F w) = 0 := by
  have hc : ContinuousAt (Hit.trace f) (x,0) :=
    f.continuous.continuousAt (f.domain.mem_nhds (f.initial _))
  have hu : ∀ᶠ p : ℂ × ℝ in 𝓝 (x,0), f.live p.1 p.2 ∧ slit v (f.run p.1 p.2) ∧
      F (f.run p.1 p.2) ≠ 0 ∧ (0 < p.2 → AnalyticAt ℝ (Hit.trace f) p) := by
    have ht : Tendsto (Hit.trace f) (𝓝 (x,0)) (𝓝 x) := by
      simpa only [show Hit.trace f (x,0) = x from f.start x] using hc.tendsto
    exact (show ∀ᶠ p : ℂ × ℝ in 𝓝 (x,0), f.live p.1 p.2 from f.domain.mem_nhds
      (f.initial x)).and ((ht.eventually (slit_open hv hx)).and
        (((ha.continuousAt.tendsto.comp ht).eventually (eventually_ne_nhds hn)).and
        (Hit.short hd ha)))
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨a,b,hb,hV'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨T,ht,htb⟩ := exists_between hb.2
  have hs (w : ℂ) (hw : w ∈ U) (t : ℝ) (ht : 0 ≤ t) (htb : t < b) :=
    h (show (w,t) ∈ U ×ˢ V from ⟨hw,hV' ⟨hb.1.trans_le ht,htb⟩⟩)
  obtain ⟨hl,_,hF,hA⟩ := hs x (mem_of_mem_nhds hU) T ht.le htb
  obtain ⟨G,τ,hτ,hτ₀,hG⟩ := section_time hd ht hl (hA ht) hF
  let H (w : ℂ) := f.run w (τ w)
  have hH : AnalyticAt ℝ H x :=
    (hA ht).comp_of_eq (analyticAt_id.prod hτ) (by simp [hτ₀])
  have hlim : Tendsto τ (𝓝 x) (𝓝 T) := hτ₀ ▸ hτ.continuousAt.tendsto
  have hpair := tendsto_id.prodMk_nhds hlim
  refine ⟨H,?_⟩
  filter_upwards [hU,hlim.eventually (Ioo_mem_nhds ht htb),
    hH.eventually_analyticAt,hpair.eventually (eventually_eventually_nhds.mpr hG)]
    with w hw ht' ha' hg
  have hl' := (hs w hw (τ w) ht'.1.le ht'.2).1
  refine ⟨label_run ht'.1.le hl' (fun u hu =>
    (hs w hw u hu.1.le (hu.2.trans_lt ht'.2)).2.1.2),
    ha'.differentiableAt,derivative_zero hd ha'.differentiableAt ?_⟩
  have hr : Tendsto (f.run w) (𝓝 0) (𝓝 w) := by
    simpa only [f.start] using (hd w 0 le_rfl (f.initial _)).continuousAt.tendsto
  have hs' : Tendsto (fun t => τ w - t) (𝓝 0) (𝓝 (τ w)) := by
    simpa using (show ContinuousAt (fun t => τ w - t) 0 by fun_prop).tendsto
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds ht'.1 : ∀ᶠ t in 𝓝 0, t < τ w).filter_mono
    nhdsWithin_le_nhds,((hr.prodMk_nhds hs').eventually hg).filter_mono nhdsWithin_le_nhds]
    with t ht₀ htt hgt
  have he := f.evolve w t (τ w-t) ht₀ (sub_nonneg.mpr htt.le) (by simpa using hl')
  rw [add_sub_cancel] at he
  have he' := hgt.mp ((congrArg G he.symm).trans (hg.self_of_nhds.mpr rfl))
  change τ (f.run w t) = τ w - t at he'
  unfold H
  rw [he']
  exact he.symm

private theorem locally_constant {α : Type*} {g : ℝ → α}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ u in 𝓝[Icc 0 1] t, g u = g t) : g 0 = g 1 := by
  let _ : TopologicalSpace α := ⊥
  let _ : DiscreteTopology α := ⟨rfl⟩
  have hg : ContinuousOn g (Icc 0 1) :=
    fun t ht => tendsto_const_nhds.congr' ((h t ht).mono fun _ hu => hu.symm)
  exact isPreconnected_Icc.constant hg (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)

/-- The first-hit label is constant on tangent paths in the slit plane
near an isolated analytic equilibrium. The speed can vanish or change sign. -/
theorem label_tracks (hd : f.Solves F) (ha : AnalyticAt ℝ F 0)
    (hi : ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → F z ≠ 0) (hv : ‖v‖ = 1) :
    Tracks F (slit v) (label f v) := by
  refine ⟨_,ha.eventually_analyticAt.and hi,?_⟩
  intro z hz
  apply locally_constant (g := label f v ∘ z)
  intro t ht
  obtain ⟨⟨ht₁,ht₂⟩,ht₃,r,hr⟩ := hz t ht
  obtain ⟨H,hH⟩ := projection hd ht₁ (ht₂ ht₃.1) hv ht₃
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hr.continuousAt.tendsto.eventually hH)
  have hc : Convex ℝ (Icc (0:ℝ) 1 ∩ Ioo a b) := (convex_Icc (0:ℝ) 1).inter (convex_Ioo a b)
  have hd' (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1 ∩ Ioo a b) : HasDerivAt (H ∘ z) 0 u := by
    obtain ⟨_,hf,he⟩ := hs hu.2
    obtain ⟨s,hs'⟩ := (hz u hu.1).2.2
    simpa only [map_smul,he,smul_zero] using hf.hasFDerivAt.comp_hasDerivAt u hs'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hab.1 hab.2)]
    with u hu hu'
  have he := hc.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun y hy => (hd' y hy).differentiableAt) (fun y hy => by simp [(hd' y hy).deriv])
    ⟨ht,hab⟩ ⟨hu,hu'⟩
  have he' : H (z u) = H (z t) := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using he))
  exact (hs hu').1.trans ((congrArg (label f v) he').trans (hs hab).1.symm)

end Plane.Foliate.Circuit
