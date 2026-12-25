import Plane.ReturnCycles

/-!
# The local projection suffices for the tube hypothesis

We only require that points near a fixed section point can reach any
prescribed small section interval around it. This is finite-time
persistence of a transverse hit.
-/

namespace Plane.Return.Section
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] {f : Evolution E}
    {P : ℝ → ℝ} {a : ℝ} (S : Section f P a)

def Projection : Prop :=
  ∀ r ∈ Fixed P a, ∀ U ∈ 𝓝 r, {y | ∃ s ∈ U, S.ray s ∈ orbit f y} ∈ 𝓝 (S.ray r)

lemma unique_ray {r s : ℝ} (hfirst : S.First) (hr : r ∈ Fixed P a)
    (hs : 0 < s) (hy : S.ray s ∈ orbit f (S.ray r)) : s = r := by
  obtain ⟨t,ht,hl,h⟩ := hy
  rcases ht.eq_or_lt with h0|ht'
  · rw [← h0,f.start] at h
    rw [← S.norm_ray r hr.1.1,← S.norm_ray s hs,h]
  · have hi (n : ℕ) : P^[n] r ∈ Ioo 0 a := by rw [Function.iterate_fixed hr.2]; exact hr.1
    obtain ⟨n,_,he⟩ := S.ray_hit hfirst hi hs ht' hl h
    rw [Function.iterate_fixed hr.2] at he
    exact he.symm

theorem tubes_of_projection (hfirst : S.First) (hproj : S.Projection)
    (hc : ContinuousOn S.ray (Ici 0)) (hz : S.ray 0 = 0) : S.Tubes := by
  intro r hr U hU
  obtain ⟨W,hW,hW',hrW⟩ := mem_nhds_iff.mp hU
  let A := {y | ∃ s ∈ W, S.ray s ∈ orbit f y}
  let B := {y | ∀ s > 0, S.ray s = y → s ∈ W}
  refine ⟨interior (A ∩ B),isOpen_interior,?_,?_,?_⟩
  · intro y hy
    apply mem_interior_iff_mem_nhds.mpr
    have hmem : S.ray r ∈ orbit f y := by
      rw [(orbit_periodic (S.periodic_of_fixed hr) hy).2]
      exact orbit_self _ _
    obtain ⟨t,ht,hl,he⟩ := hmem
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [f.fixed _ ht] at he
      exact (norm_pos_iff.mp (show 0 < ‖S.ray r‖ by rw [S.norm_ray _ hr.1.1]; exact hr.1.1))
        he.symm
    apply inter_mem
    · have hl' : ∀ᶠ z in 𝓝 y, f.live z t :=
        (f.domain.preimage (continuous_id.prodMk (continuous_const (y := t)))).mem_nhds hl
      have hct : ContinuousAt (fun z => f.run z t) y :=
        (f.continuous.continuousAt (f.domain.mem_nhds hl)).comp
          (continuous_id.prodMk (continuous_const (y := t))).continuousAt
      have hA : A ∈ 𝓝 (f.run y t) := by rw [he]; exact hproj r hr W (hW'.mem_nhds hrW)
      filter_upwards [hl',hct.preimage_mem_nhds hA] with z hzl hza
      obtain ⟨s,hs,hs'⟩ := hza
      exact ⟨s,hs,orbit_trans ⟨t,ht,hzl,rfl⟩ hs'⟩
    · let d := ‖y‖ + 1
      let K := Icc 0 d \ W
      have hcl : IsClosed (S.ray '' K) :=
        ((isCompact_Icc.diff hW').image_of_continuousOn
          (hc.mono (fun _ hx => hx.1.1))).isClosed
      have hnot : y ∈ (S.ray '' K)ᶜ := by
        rintro ⟨s,hs,rfl⟩
        rcases hs.1.1.eq_or_lt with hzero|hpos
        · exact hy0 (hzero ▸ hz)
        · exact hs.2 ((S.unique_ray hfirst hr hpos hy).symm ▸ hrW)
      filter_upwards [hcl.isOpen_compl.mem_nhds hnot,
        continuous_norm.continuousAt (gt_mem_nhds (show ‖y‖ < d by dsimp [d]; linarith))]
        with z hn hlt
      intro s hs he
      by_contra hbad
      have hsd : s < d := by rw [← S.norm_ray _ hs,he]; exact hlt
      exact hn ⟨s,⟨⟨hs.le,hsd.le⟩,hbad⟩,he⟩
  · intro y hy
    obtain ⟨s,hs,hmem⟩ := (interior_subset hy).1
    exact ⟨s,hW hs,hmem⟩
  · exact fun s hs hy => hW ((interior_subset hy).2 s hs rfl)

end Plane.Return.Section
