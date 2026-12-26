import Plane.PassageBox

/-! # Moving between a nearby point and its transverse coordinate -/
noncomputable section
namespace Plane.Passage
open Plane.Transverse Plane.Evolution Set Filter Topology Complex

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {x y : ℂ} {T : ℝ}
  {e : OpenPartialHomeomorph ℂ ℂ}

theorem thin (e : OpenPartialHomeomorph ℂ ℂ) (hy : y ∈ e.target) :
    ∃ᶠ z in 𝓝 y, (e.symm z).re ≠ 0 := by
  let g (r : ℝ) := e.symm y + (r:ℂ)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (e.symm y)) := by
    have h : Continuous g := by unfold g;fun_prop
    simpa [g] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hs := e.map_target hy
  have ht : Tendsto (e ∘ g) (𝓝[>] 0) (𝓝 y) := by
    simpa only [e.right_inv hy] using (e.continuousAt hs).tendsto.comp hg
  by_cases hz : (e.symm y).re = 0
  · apply ht.frequently
    apply Eventually.frequently
    filter_upwards [hg.eventually (e.open_source.eventually_mem hs),self_mem_nhdsWithin]
      with r hr hr'
    rw [Function.comp_apply,e.left_inv hr]
    simpa [g,hz] using (show 0 < r from hr').ne'
  intro h'
  exact h'.self_of_nhds hz

theorem cycles_run (hr : f.Reverses b) (hf : f.ForwardComplete)
    (hb : b.ForwardComplete) (x : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    f.run x t ∈ f.Cycles ↔ x ∈ f.Cycles := by
  refine ⟨?_,fun h => hr.forward_cycle hf h ht⟩
  rw [hr.cycles_eq]
  intro h
  have hu := hr.symm.forward_cycle hb h ht
  rwa [(hr.forward x t ht (hf _ _ ht)).2] at hu

theorem cycles_box (hr : f.Reverses b) (hf : f.ForwardComplete)
    (hb : b.ForwardComplete) (he : (⇑e) = box f b F x) (hy : y ∈ e.target) :
    y ∈ f.Cycles ↔ line F x (e.symm y).re ∈ f.Cycles := by
  have h := e.right_inv hy
  rw [he,box,signed,splice] at h
  split at h
  · rename_i ht
    have hh := cycles_run hr hf hb (line F x (e.symm y).re) _ ht
    rwa [h] at hh
  · rename_i ht
    have hh := cycles_run hr.symm hb hf (line F x (e.symm y).re) _ (neg_nonneg.mpr (not_le.mp ht).le)
    rwa [h,← hr.cycles_eq] at hh

theorem fiber (hr : f.Reverses b)
    (hp : f.Returns x) (he : (⇑e) = box f b F x) (hy : y ∈ e.target)
    (hz : (e.symm y).re = 0) : y ∈ f.Cycle x := by
  have h := e.right_inv hy
  rw [he,box,hz,origin,signed,splice] at h
  split at h
  · rename_i ht
    exact ⟨_,ht,h⟩
  · rename_i ht
    let a := -(e.symm y).im
    have ha : 0 ≤ a := neg_nonneg.mpr (not_le.mp ht).le
    obtain ⟨U,hU,hp'⟩ := hp.repeat
    obtain ⟨n,hn⟩ := exists_nat_gt (a/U)
    have h' := (div_lt_iff₀ hU).mp hn
    refine ⟨n*U-a,sub_nonneg.mpr h'.le,?_⟩
    have he' := hr.backward_from (hp' n).1 (show a ∈ Icc 0 (n*U) from ⟨ha,h'.le⟩)
    rw [(hp' n).2] at he'
    exact he'.symm.trans h

theorem hit (hr : f.Reverses b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (he : (⇑e) = box f b F x) (hT : 0 < T)
    (hy : f.run y T ∈ e.target) (ht : (e.symm (f.run y T)).im < T) :
    f.run y (T-(e.symm (f.run y T)).im) = line F x (e.symm (f.run y T)).re := by
  have h := e.right_inv hy
  rw [he,box,signed,splice] at h
  let a := (e.symm (f.run y T)).im
  let z := line F x (e.symm (f.run y T)).re
  split at h
  · rename_i ha
    change f.run y (T-a) = z
    rw [← hr.backward_from (hf y T hT.le) (show a ∈ Icc 0 T from ⟨ha,ht.le⟩)]
    exact (congrArg (fun u => b.run u a) h.symm).trans (hr.forward z a ha (hf _ _ ha)).2
  · rename_i ha
    have ha' : 0 ≤ -a := neg_nonneg.mpr (not_le.mp ha).le
    change f.run y (T+ -a) = z
    rw [f.evolve _ _ _ hT.le ha' (hf _ _ (add_nonneg hT.le ha'))]
    exact (congrArg (fun u => f.run u (-a)) h.symm).trans (hr.backward z _ ha' (hb _ _ ha')).2

theorem no_collision (hr : f.Reverses b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (he : (⇑e) = box f b F x) {r q s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h₁ : (⟨r,s-t⟩:ℂ) ∈ e.source) (h₂ : (q:ℂ) ∈ e.source)
    (h : f.run (line F x r) s = f.run (line F x q) t) : r = q := by
  have hu := Pole.shift (x := line F x r) hr.symm hf hb (s-t) t ht
  rw [sub_add_cancel,show splice b f (line F x r) s = f.run (line F x r) s by simp [splice,hs],h] at hu
  have h' := congrArg (fun u => b.run u t) hu
  rw [(hr.forward _ _ ht (hf _ _ ht)).2,(hr.forward _ _ ht (hf _ _ ht)).2] at h'
  have eq : e ⟨r,s-t⟩ = e (q:ℂ) := by
    rw [he]
    change splice b f (line F x r) (s-t) = splice b f (line F x q) 0
    rw [h']
    simp [splice,f.start]
  exact congrArg Complex.re (e.injOn h₁ h₂ eq)

end Plane.Passage
