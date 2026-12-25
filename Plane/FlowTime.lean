import Plane.FlowLimit

/-!
# Preservation of stability by positive changes of speed

For maximal partial flows, equality of oriented orbit images suffices.
Bounded continuation is essential when transferring existence. No
estimate comparing the two time parameters at infinity is needed.
-/

open Set Filter Metric Topology

namespace Plane.Evolution

variable {E : Type*} [NormedAddCommGroup E] {f g : Evolution E}

/-- Inclusion of entire forward orbit images, point by point. -/
def Follows (f g : Evolution E) : Prop :=
  ∀ x t, 0 ≤ t → f.live x t → ∃ s, 0 ≤ s ∧ g.live x s ∧ g.run x s = f.run x t

structure SameOrbits (f g : Evolution E) : Prop where
  forward : f.Follows g
  backward : g.Follows f

theorem SameOrbits.symm (h : SameOrbits f g) : SameOrbits g f := ⟨h.backward,h.forward⟩

theorem Follows.stable (h : f.Follows g) (hg : g.LS) : f.LS := by
  intro ε he
  obtain ⟨δ,hδ,hnear⟩ := hg ε he
  refine ⟨δ,hδ,fun x hx => ?_⟩
  have hbound : ∀ t, 0 ≤ t → f.live x t → ‖f.run x t‖ < ε := by
    intro t ht hl
    obtain ⟨s,hs,_,heq⟩ := h x t ht hl
    rw [← heq]
    exact (hnear _ hx s hs).2
  intro t ht
  have hl := f.continuation x ε (fun s hs hl => (hbound s hs hl).le) t ht
  exact ⟨hl,hbound t ht hl⟩

theorem Attracted.bounded {x : E} (ha : g.Attracted x) :
    ∃ R : ℝ, ∀ t, 0 ≤ t → ‖g.run x t‖ ≤ R := by
  obtain ⟨T,hT⟩ := Metric.tendsto_atTop.mp ha.2 1 zero_lt_one
  have hl := ha.1 (max T 0) (le_max_right _ _)
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_run hl)).isBounded.exists_norm_le
  refine ⟨max M 1,fun t ht => ?_⟩
  rcases le_total T t with h | h
  · exact le_trans (by simpa [dist_zero_right] using (hT t h).le) (le_max_right _ _)
  · exact (hM _ ⟨t,⟨ht,h.trans (le_max_left _ _)⟩,rfl⟩).trans (le_max_left _ _)

theorem SameOrbits.attraction (h : SameOrbits f g) (hg : g.LS)
    {x : E} (ha : g.Attracted x) : f.Attracted x := by
  obtain ⟨R,hR⟩ := ha.bounded
  have hl : ∀ t, 0 ≤ t → f.live x t := by
    apply f.continuation x R
    intro t ht hlt
    obtain ⟨s,hs,_,heq⟩ := h.forward _ _ ht hlt
    rw [← heq]
    exact hR _ hs
  refine ⟨hl,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hstay⟩ := h.forward.stable hg ε hε
  obtain ⟨s,hs,hs'⟩ := ((Metric.tendsto_nhds.mp ha.2 δ hδ).and (eventually_ge_atTop 0)).exists
  obtain ⟨t,ht,_,heq⟩ := h.backward _ _ hs' (ha.1 _ hs')
  rw [dist_zero_right,← heq] at hs
  refine ⟨t,fun u hu => ?_⟩
  have he := f.evolve x t (u-t) ht (sub_nonneg.mpr hu) (hl _ (add_nonneg ht (sub_nonneg.mpr hu)))
  rw [add_sub_cancel] at he
  rw [dist_zero_right,he]
  exact (hstay _ hs _ (sub_nonneg.mpr hu)).2

theorem SameOrbits.ls (h : SameOrbits f g) : f.LS ↔ g.LS :=
  ⟨h.backward.stable,h.forward.stable⟩

theorem SameOrbits.las (h : SameOrbits f g) : f.LAS ↔ g.LAS := by
  constructor
  · rintro ⟨hs,r,hr,ha⟩
    exact ⟨h.ls.mp hs,r,hr,fun x hx => h.symm.attraction hs (ha x hx)⟩
  · rintro ⟨hs,r,hr,ha⟩
    exact ⟨h.ls.mpr hs,r,hr,fun x hx => h.attraction hs (ha x hx)⟩

theorem SameOrbits.gas (h : SameOrbits f g) : f.GAS ↔ g.GAS :=
  ⟨fun hf => ⟨h.ls.mp hf.1,fun x => h.symm.attraction hf.1 (hf.2 x)⟩,
   fun hg => ⟨h.ls.mpr hg.1,fun x => h.attraction hg.1 (hg.2 x)⟩⟩

end Plane.Evolution
