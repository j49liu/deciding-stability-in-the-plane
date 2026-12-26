import Plane.SectorAnalyticFan

/-!
# Transfer from a signed analytic branch to the local zero set

On a smaller compact parameter interval, the images of all other
branches and of the part outside any chosen parameter neighborhood
miss the given nonzero point. These compact images can therefore be
excluded in a whole neighborhood of that point.
-/
noncomputable section
namespace Plane.Sector
open Filter Topology Set Euler.Net
open Escape (coords)
open Resolve.Arm (Parametrizes)

private theorem local_coverage {F : Pt → Pt} {C : Set (ℝ → Pt)} {r : ℝ}
    (h : Parametrizes F C r) {γ : ℝ → Pt} (hγ : γ ∈ C) :
    ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 → ∀ U ∈ 𝓝 s, ∀ᶠ y in 𝓝 (γ s),
      F y = 0 → ∃ t ∈ U, γ t = y := by
  let b := r/2
  have hb : 0 < b := half_pos h.pos
  have hl : b < r := half_lt_self h.pos
  have hi : Icc (-b) b ⊆ Ioo (-r) r := Icc_subset_Ioo (neg_lt_neg hl) hl
  have hc : Tendsto γ (𝓝 0) (𝓝 0) := by
    simpa only [h.center _ hγ] using
      (h.analytic γ hγ 0 ⟨neg_lt_zero.mpr h.pos,h.pos⟩).continuousAt.tendsto
  filter_upwards [hc.eventually (h.covers b ⟨hb,hl.le⟩).eventually_nhds,
    Ioo_mem_nhds (neg_lt_zero.mpr h.pos) h.pos] with s hs ht hn U hU
  let V (η : ℝ → Pt) := {t | γ = η ∧ t ∈ interior U}
  let K (η : ℝ → Pt) := Icc (-b) b \ V η
  have hm : ∀ᶠ y in 𝓝 (γ s), ∀ η ∈ C, y ∉ η '' K η := by
    apply (eventually_all_finite h.finite).mpr
    intro η hη
    have ho : IsOpen (V η) := (isOpen_const (p := γ = η)).inter isOpen_interior
    have hk : IsCompact (η '' K η) :=
      (isCompact_Icc.diff ho).image_of_continuousOn
        (fun u hu => (h.analytic _ hη u (hi hu.1)).continuousAt.continuousWithinAt)
    apply hk.isClosed.isOpen_compl.mem_nhds
    rintro ⟨u,hu,he⟩
    obtain ⟨heq,rfl⟩ := h.separate γ hγ η hη s ht u (hi hu.1) hn he.symm
    exact hu.2 ⟨heq,mem_interior_iff_mem_nhds.mpr hU⟩
  have hne := (h.inside γ hγ s ht hn).1
  filter_upwards [hm,hs,eventually_ne_nhds hne] with y hy hy' hy₀ hyF
  obtain ⟨η,hη,t,ht',he⟩ := (hy' hy₀).mp hyF
  have hv : t ∈ V η := by
    by_contra ht''
    exact hy η hη ⟨t,⟨⟨ht'.1.le,ht'.2.le⟩,ht''⟩,he⟩
  exact ⟨t,interior_subset hv.2,by rw [hv.1,he]⟩

theorem zero_transfer {X : ℂ → ℂ} {P : ℂ → Prop}
    (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hn : ¬ X =ᶠ[𝓝 0] 0)
    (hp : ∀ γ : ℝ → ℂ, AnalyticAt ℝ γ 0 → γ 0 = 0 → (¬ γ =ᶠ[𝓝 0] 0) →
      (∀ᶠ s in 𝓝 (0:ℝ), X (γ s) = 0) → ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 →
      (∀ U ∈ 𝓝 s, ∀ᶠ y in 𝓝 (γ s), X y = 0 → ∃ t ∈ U, γ t = y) → P (γ s)) :
    ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → X z = 0 → P z := by
  have hc : Tendsto coords (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa using coords.continuousAt.tendsto (x := 0)
  have hf : AnalyticAt ℝ (pointField X) 0 :=
    (coords.analyticAt _).comp (ha.comp_of_eq (coords.symm.analyticAt _) (map_zero _))
  have hne : ¬ pointField X =ᶠ[𝓝 0] 0 := by
    intro h
    apply hn
    filter_upwards [hc.eventually h] with z hz'
    exact coords.map_eq_zero_iff.mp ((pointField_coords X z).symm.trans hz')
  obtain ⟨C,r,h⟩ := Resolve.Arm.parametrize hf hne
  have hP : ∀ᶠ s in 𝓝 (0:ℝ), ∀ γ ∈ C, s ≠ 0 → P (coords.symm (γ s)) := by
    apply (eventually_all_finite h.finite).mpr
    intro γ hγ
    let g := coords.symm ∘ γ
    have hg : AnalyticAt ℝ g 0 := (coords.symm.analyticAt _).comp
      (h.analytic _ hγ 0 ⟨neg_lt_zero.mpr h.pos,h.pos⟩)
    have hg₀ : g 0 = 0 := by simp [g,h.center _ hγ]
    have hg' : ¬ g =ᶠ[𝓝 0] 0 := by
      intro he
      apply h.nonconstant hγ
      filter_upwards [he] with t ht
      exact coords.symm.map_eq_zero_iff.mp ht
    have hx : ∀ᶠ s in 𝓝 (0:ℝ), X (g s) = 0 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr h.pos) h.pos] with s hs
      by_cases hs' : s = 0
      · rw [hs',hg₀,hz]
      exact coords.map_eq_zero_iff.mp (h.inside _ hγ s hs hs').2
    filter_upwards [hp g hg hg₀ hg' hx,local_coverage h hγ] with s hs hl hs'
    apply hs hs'
    intro U hU
    have ht : Tendsto coords (𝓝 (g s)) (𝓝 (γ s)) := by
      simpa [g] using coords.continuousAt.tendsto (x := g s)
    filter_upwards [ht.eventually (hl hs' U hU)] with y hy hy'
    obtain ⟨u,hu,he⟩ := hy (by rw [pointField_coords,hy',map_zero])
    exact ⟨u,hu,by simp [g,he]⟩
  obtain ⟨d,hd,hδ⟩ := Metric.eventually_nhds_iff.mp hP
  filter_upwards [hc.eventually (h.covers (min d r) ⟨lt_min hd h.pos,min_le_right _ _⟩)]
    with z hcov hnz hx
  have hn' : coords z ≠ 0 := mt coords.map_eq_zero_iff.mp hnz
  obtain ⟨γ,hγ,t,ht,he⟩ := (hcov hn').mp (by rw [pointField_coords,hx,map_zero])
  have ht' : t ≠ 0 := fun heq => hn' (he.symm.trans (heq ▸ h.center γ hγ))
  have hd' : dist t 0 < d := by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (abs_lt.mpr ht).trans_le (min_le_left _ _)
  simpa only [he,coords.symm_apply_apply] using hδ hd' γ hγ ht'

end Plane.Sector
