import Plane.PoleRays
import Plane.FlowAnnulus

/-!
# Isolation of a periodic trajectory as a subset of the plane

A neighborhood isolating the base point can be pulled back along the
flow for all nonnegative times. The resulting open set isolates the
whole orbit, in the sense that every periodic orbit meeting it agrees
with the reference orbit.
-/

open Set Filter Topology

namespace Plane.Evolution
variable {E : Type*} [NormedAddCommGroup E] {f g b : Evolution E} {x y : E}

theorem Returns.live (hp : f.Returns x) (t : ℝ) (ht : 0 ≤ t) : f.live x t := by
  obtain ⟨T,hT,h⟩ := hp.repeat
  obtain ⟨n,hn⟩ := exists_nat_gt (t/T)
  exact live_mono (h n).1 ⟨ht,((div_lt_iff₀ hT).mp hn).le⟩

theorem Follows.cycle_subset (h : f.Follows g) (hp : f.Returns x) :
    f.Cycle x ⊆ g.Cycle x := by
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨s,hs,_,he⟩ := h _ _ ht (hp.live t ht)
  exact ⟨s,hs,he⟩

theorem SameOrbits.cycle (h : f.SameOrbits g) (hp : f.Returns x) (hq : g.Returns x) :
    f.Cycle x = g.Cycle x :=
  (h.forward.cycle_subset hp).antisymm (h.backward.cycle_subset hq)

theorem ForwardComplete.cycle_subset (hf : f.ForwardComplete) (hy : y ∈ f.Cycle x) :
    f.Cycle y ⊆ f.Cycle x := by
  obtain ⟨s,hs,rfl⟩ := hy
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨s+t,show 0 ≤ s+t from add_nonneg hs ht,f.evolve x s t hs ht (hf _ _ (add_nonneg hs ht))⟩

theorem Returns.cycle_symm (hp : f.Returns x) (hy : y ∈ f.Cycle x) :
    x ∈ f.Cycle y := by
  obtain ⟨s,hs,rfl⟩ := hy
  obtain ⟨T,hT,h⟩ := hp.repeat
  obtain ⟨n,hn⟩ := exists_nat_gt (s/T)
  have ht := sub_nonneg.mpr ((div_lt_iff₀ hT).mp hn).le
  refine ⟨n*T-s,ht,?_⟩
  rw [← f.evolve _ _ _ hs ht (hp.live _ (add_nonneg hs ht)),add_sub_cancel,(h n).2]

theorem ForwardComplete.cycle_eq (hf : f.ForwardComplete) (hp : f.Returns x)
    (hy : y ∈ f.Cycle x) : f.Cycle y = f.Cycle x :=
  (hf.cycle_subset hy).antisymm (hf.cycle_subset (hp.cycle_symm hy))

theorem IsolatedCycle.neighborhood (hx : f.IsolatedCycle x) (hf : f.ForwardComplete)
    (hr : f.Reverses b) :
    ∃ U, IsOpen U ∧ f.Cycle x ⊆ U ∧ ∀ y ∈ f.Cycles, y ∈ U → f.Cycle y = f.Cycle x := by
  obtain ⟨V,hV,ho,hxV⟩ := mem_nhds_iff.mp hx.2
  refine ⟨{y | ∃ t, 0 ≤ t ∧ f.run y t ∈ V},isOpen_iff_mem_nhds.mpr ?_,?_,?_⟩
  · rintro y ⟨t,ht,h⟩
    filter_upwards [(continuous_at_time (hf y t ht)).preimage_mem_nhds (ho.mem_nhds h)]
      with z hz
    exact ⟨t,ht,hz⟩
  · intro y hy
    obtain ⟨t,ht,he⟩ := hx.1.2.cycle_symm hy
    exact ⟨t,ht,he.symm ▸ hxV⟩
  · rintro y hy ⟨t,ht,h⟩
    have ha : f.run y t ∈ f.Cycle x := hV h (hr.forward_cycle hf hy ht)
    exact (hf.cycle_eq hy.2 ⟨t,ht,rfl⟩).symm.trans (hf.cycle_eq hx.1.2 ha)

end Plane.Evolution
