import Plane.FlowSection

/-!
# Bounded orbits, local attraction and small periodic orbits

The ordered-section hypothesis supplies the planar limit-set step.
The tests themselves do not need a bound on the periods.
-/

open Set Filter Metric Topology

namespace Plane.Evolution

variable {E : Type*} [NormedAddCommGroup E] {f b : Evolution E}

def Trapped (f : Evolution E) (x : E) (R : ℝ) :=
  ∀ t, 0 ≤ t → f.live x t ∧ ‖f.run x t‖ ≤ R

def SmallCycles (f : Evolution E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x, x ≠ 0 ∧ f.Returns x ∧
    ∀ t, 0 ≤ t → ‖f.run x t‖ < ε

theorem Trapped.bound_cluster {x y : E} {R : ℝ} (h : f.Trapped x R)
    (hy : MapClusterPt y atTop (f.run x)) : ‖y‖ ≤ R := by
  by_contra! hlt
  have hver : ∃ᶠ t in atTop, R < ‖f.run x t‖ :=
    hy.frequently ((isOpen_lt continuous_const continuous_norm).mem_nhds hlt)
  obtain ⟨t,ht,ht'⟩ := frequently_atTop.mp hver 0
  exact ht'.not_ge (h _ ht).2

theorem Trapped.cluster {x y : E} {R : ℝ} (h : f.Trapped x R)
    (hf : f.ForwardComplete) (hy : MapClusterPt y atTop (f.run x)) : f.Trapped y R :=
  fun _ ht => ⟨hf _ _ ht,h.bound_cluster (hf.cluster_forward hy ht)⟩

theorem Trapped.no_escape {x : E} {R : ℝ} (h : f.Trapped x R) :
    ¬ f.Escapes x := by
  intro he
  obtain ⟨t,ht,ht'⟩ := ((he.large R).and (eventually_ge_atTop 0)).exists
  exact ht.not_ge (h _ ht').2

theorem LS.attracted_of_cluster {x y : E} (h : f.LS)
    (hf : f.ForwardComplete) (hy : MapClusterPt y atTop (f.run x)) (ha : f.Attracted y) :
    f.Attracted x := by
  refine ⟨hf x,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := h ε hε
  obtain ⟨t,ht,ht'⟩ := ((ha.small hδ).and (eventually_ge_atTop 0)).exists
  have hver : ∃ᶠ s in atTop, ‖f.run x s‖ < δ :=
    (hf.cluster_forward hy ht').frequently
      ((isOpen_lt continuous_norm continuous_const).mem_nhds ht)
  obtain ⟨s,hs0,hs'⟩ := frequently_atTop.mp hver 0
  refine ⟨s,fun u hu => ?_⟩
  have hup := sub_nonneg.mpr hu
  have heq := f.evolve x s (u-s) hs0 hup (hf _ _ (add_nonneg hs0 hup))
  rw [add_sub_cancel] at heq
  rw [dist_zero_right, heq]
  exact (hs _ hs' _ hup).2

theorem SmallCycles.not_las (h : f.SmallCycles) : ¬ f.LAS := by
  rintro ⟨_,r,hr,ha⟩
  obtain ⟨x,hx,hp,hsmall⟩ := h r hr
  exact hp.not_attracted hx (ha x (by simpa [f.start] using hsmall 0 le_rfl))

variable [ProperSpace E]

/-- A bounded orbit with a periodic-orbit-free limit either converges
to zero or accumulates at a nonzero point that converges to zero. -/
theorem Trapped.connection {x : E} {R : ℝ} (h : f.Trapped x R) (hx : x ≠ 0)
    (hr : Reverses f b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hs : f.OrderedSections b) (ha : f.AcyclicLimit x) :
    f.Attracted x ∨ ∃ y, y ≠ 0 ∧ MapClusterPt y atTop (f.run x) ∧ f.Attracted y := by
  rcases hf.pole_or_cluster x with h0 | ⟨y,hy,hy'⟩
  · exact .inl (h0.resolve_right h.no_escape)
  have hp := (hs.limit_connections hr hf hb hx ha y hy hy').1
  exact .inr ⟨y,hy,hy',hp.resolve_right (h.cluster hf hy').no_escape⟩

theorem Trapped.stable_attraction {x : E} {R : ℝ} (h : f.Trapped x R)
    (hr : Reverses f b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hs : f.OrderedSections b) (ha : f.AcyclicLimit x) (hl : f.LS) :
    f.Attracted x := by
  by_cases hx : x = 0
  · subst x
    exact ⟨f.origin,tendsto_const_nhds.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (f.fixed _ ht).symm)⟩
  rcases h.connection hx hr hf hb hs ha with h0 | ⟨y,_,hy,hy'⟩
  · exact h0
  · exact hl.attracted_of_cluster hf hy hy'

/-- Boundedness and stability reduce GAS to the absence of cycles. -/
theorem Reverses.gas_iff_acyclic_of_bounded (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (hs : f.OrderedSections b)
    (hl : f.LS) (hbound : ∀ x, ∃ R, f.Trapped x R) : f.GAS ↔ f.Acyclic := by
  refine ⟨GAS.acyclic,fun ha => ⟨hl,fun x => ?_⟩⟩
  obtain ⟨R,h⟩ := hbound x
  exact h.stable_attraction hr hf hb hs (fun y hy _ => ha y hy) hl

theorem LS.small_cycles_of_not_las (hl : f.LS)
    (hr : Reverses f b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hs : f.OrderedSections b) (hn : ¬ f.LAS) : f.SmallCycles := by
  intro ε hε
  by_contra hnone
  obtain ⟨δ,hδ,hstay⟩ := hl _ (half_pos hε)
  refine hn ⟨hl,δ,hδ,fun x hx => ?_⟩
  have ht : f.Trapped x (ε/2) :=
    fun t hp => ⟨(hstay _ hx t hp).1,(hstay _ hx t hp).2.le⟩
  refine ht.stable_attraction hr hf hb hs ?_ hl
  intro y hy hacc hret
  exact hnone ⟨y,hy,hret,fun t hp => ((ht.cluster hf hacc _ hp).2).trans_lt
    (half_lt_self hε)⟩

/-- The compact tests of Section 11.2. The geometric trapping
hypothesis is only used for the implication from small cycles to LS. -/
theorem Reverses.small_cycle_tests (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (hs : f.OrderedSections b)
    (htrap : f.SmallCycles → f.LS) :
    (f.LS ↔ b.SmallExits ∨ f.SmallCycles) ∧
    (f.LAS ↔ b.SmallExits ∧ ¬ f.SmallCycles) := by
  constructor
  · constructor
    · intro hl
      by_cases ha : f.LAS
      · exact .inl (hr.smallExits_of_las ha)
      · exact .inr (hl.small_cycles_of_not_las hr hf hb hs ha)
    · exact Or.rec hr.ls_of_smallExits htrap
  · refine ⟨fun ha => ⟨hr.smallExits_of_las ha,fun h => h.not_las ha⟩,?_⟩
    rintro ⟨he,hn⟩
    by_contra h
    exact hn ((hr.ls_of_smallExits he).small_cycles_of_not_las hr hf hb hs h)


/-- Second part of the backward semiorbit lemma. This version works
inside any sufficiently small disk with no full periodic orbit. -/
theorem Reverses.backward_connection (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (hs : b.OrderedSections f)
    (hu : ¬ f.LS) {R : ℝ} (hR : 0 < R)
    (hn : ∀ y, y ≠ 0 → b.Trapped y R → ¬ b.Returns y) :
    ∃ y, y ≠ 0 ∧ b.Trapped y R ∧ b.Attracted y := by
  obtain ⟨ε,hε,htrap⟩ := hr.trapped_of_unstable hu
  obtain ⟨x,hx,hx'⟩ := htrap _ (lt_min hε hR) (min_le_left _ _)
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((lt_min hε hR).trans_eq hx.symm)
  have ht : b.Trapped x R :=
    fun t hp => ⟨(hx' t hp).1,(hx' t hp).2.trans (min_le_right _ _)⟩
  have hn' : b.AcyclicLimit x := fun y hy h => hn y hy (ht.cluster hb h)
  rcases ht.connection hx0 hr.symm hb hf hs hn' with h | ⟨y,hy,hacc,ha⟩
  · exact ⟨x,hx0,ht,h⟩
  · exact ⟨y,hy,ht.cluster hb hacc,ha⟩

omit [ProperSpace E] in
theorem Reverses.unstable_of_backward_attraction (hr : Reverses f b)
    {x : E} (hx : x ≠ 0) (ha : b.Attracted x) : ¬ f.LS := by
  intro hl
  obtain ⟨δ,hδ,hstay⟩ := hl _ (norm_pos_iff.mpr hx)
  obtain ⟨t,ht,hsmall⟩ := ((eventually_ge_atTop 0).and (ha.small hδ)).exists
  have h := (hstay _ hsmall _ ht).2
  rw [(hr.backward _ _ ht (ha.1 _ ht)).2] at h
  exact lt_irrefl _ h

/-- Local pointwise attraction needs no known radius and no invariant
neighborhood. Any instability then produces a homoclinic orbit. -/
theorem Reverses.homoclinic_of_local_attraction (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (hs : b.OrderedSections f)
    (ha : ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ < δ → f.Attracted x) (hu : ¬ f.LS) :
    ∃ x, x ≠ 0 ∧ f.Attracted x ∧ b.Attracted x := by
  obtain ⟨δ,hδ,ha⟩ := ha
  have hnear : ∀ x, b.Trapped x (δ/2) → f.Attracted x := by
    intro x ht
    apply ha
    have h := (ht 0 le_rfl).2
    rw [b.start] at h
    exact h.trans_lt (half_lt_self hδ)
  obtain ⟨y,hy,ht,hy'⟩ := hr.backward_connection hf hb hs hu (half_pos hδ)
    (fun x hx ht hp => ((hr.returns_iff _).mpr hp).not_attracted hx (hnear x ht))
  exact ⟨y,hy,hnear _ ht,hy'⟩

end Plane.Evolution
