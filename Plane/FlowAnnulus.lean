import Plane.FlowSection

/-!
# The global period annulus

We isolate the analytic-return, planar-index and finiteness inputs.
An analytic return chart gives either an open set of periodic points
or a locally isolated orbit. The boundary of the open set is invariant.
A regular boundary orbit would join the poles and cross a periodic orbit.
-/

open Set Filter Metric Topology

namespace Plane.Evolution

variable {E : Type*} [NormedAddCommGroup E] {f b : Evolution E}

def Cycles (f : Evolution E) : Set E := {x | x ≠ 0 ∧ f.Returns x}

def PeriodicInterior (f : Evolution E) := interior f.Cycles

def Cycle (f : Evolution E) (x : E) : Set E := f.run x '' Ici 0

def IsolatedCycle (f : Evolution E) (x : E) : Prop :=
  x ∈ f.Cycles ∧ ∀ᶠ y in 𝓝 x, y ∈ f.Cycles → y ∈ f.Cycle x

/-- In a local return chart the section coordinate determines
periodicity via a fixed point of the analytic return. The fiber
over the central point is a thin piece of the reference orbit. -/
structure ReturnChart (f : Evolution E) (x : E) where
  coord : E → ℝ
  P : ℝ → ℝ
  continuous : ContinuousAt coord x
  analytic : AnalyticAt ℝ P (coord x)
  fixed : ∀ᶠ y in 𝓝 x, y ∈ f.Cycles ↔ P (coord y) = coord y
  thin : ∀ᶠ y in 𝓝 x, ∃ᶠ w in 𝓝 y, coord w ≠ coord x
  fiber : ∀ᶠ y in 𝓝 x, coord y = coord x → y ∈ f.Cycle x

theorem ReturnChart.dichotomy {x : E} (S : ReturnChart f x) (hx : x ∈ f.Cycles) :
    x ∈ f.PeriodicInterior ∨ (f.IsolatedCycle x ∧ x ∉ closure f.PeriodicInterior) := by
  rcases S.analytic.eventually_eq_or_eventually_ne analyticAt_id with h | h
  · left
    exact mem_interior_iff_mem_nhds.mpr
      (show ∀ᶠ y in 𝓝 x, y ∈ f.Cycles from
        (S.fixed.and (S.continuous.eventually h)).mono fun _ hy => hy.1.mpr hy.2)
  right
  have heq : ∀ᶠ y in 𝓝 x, y ∈ f.Cycles → S.coord y = S.coord x := by
    filter_upwards [S.fixed,S.continuous.eventually (eventually_nhdsWithin_iff.mp h)]
      with y hy hne
    exact fun hp => by_contra fun hn => hne hn (hy.mp hp)
  refine ⟨⟨hx,(heq.and S.fiber).mono fun _ hy hp => hy.2 (hy.1 hp)⟩,?_⟩
  intro hc
  obtain ⟨y,hy,hthin,hlocal⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
    (S.thin.and (eventually_eventually_nhds.mpr heq))).exists
  have hper : ∀ᶠ w in 𝓝 y, w ∈ f.Cycles := mem_interior_iff_mem_nhds.mp hy
  obtain ⟨w,hw,hp,hw'⟩ := (hthin.and_eventually (hper.and hlocal)).exists
  exact hw (hw' hp)

def AnalyticReturns (f : Evolution E) : Prop :=
  ∀ x ∈ f.Cycles, Nonempty (ReturnChart f x)

theorem AnalyticReturns.no_frontier_cycles (h : f.AnalyticReturns)
    {x : E} (hx : x ∈ frontier f.PeriodicInterior) : x ∉ f.Cycles := by
  intro hp
  obtain ⟨S⟩ := h x hp
  have ho : IsOpen f.PeriodicInterior := isOpen_interior
  rw [ho.frontier_eq] at hx
  exact (S.dichotomy hp).elim hx.2 (fun hi => hi.2 hx.1)

theorem ForwardComplete.returns_forward (hf : f.ForwardComplete) {x : E}
    (hx : f.Returns x) {t : ℝ} (ht : 0 ≤ t) : f.Returns (f.run x t) := by
  obtain ⟨s,hs,_,he⟩ := hx
  refine ⟨s,hs,hf _ _ hs.le,?_⟩
  rw [← f.evolve x t s ht hs.le (hf _ _ (add_nonneg ht hs.le)), add_comm,
    f.evolve x s t hs.le ht (hf _ _ (add_nonneg hs.le ht)), he]

theorem Reverses.cycles_eq (hr : Reverses f b) : f.Cycles = b.Cycles := by
  ext x
  exact and_congr_right fun _ => hr.returns_iff x

theorem Reverses.forward_cycle (hr : Reverses f b) (hf : f.ForwardComplete)
    {x : E} (hx : x ∈ f.Cycles) {t : ℝ} (ht : 0 ≤ t) : f.run x t ∈ f.Cycles :=
  ⟨hr.nonzero hx.1 ht (hf _ _ ht),hf.returns_forward hx.2 ht⟩

noncomputable def Reverses.step (hr : Reverses f b) (hf : f.ForwardComplete)
    (hb : b.ForwardComplete) {t : ℝ} (ht : 0 ≤ t) : E ≃ₜ E where
  toFun x := f.run x t
  invFun x := b.run x t
  left_inv x := (hr.forward x t ht (hf _ _ ht)).2
  right_inv x := (hr.backward x t ht (hb _ _ ht)).2
  continuous_toFun := continuous_iff_continuousAt.mpr fun _ => continuous_at_time (hf _ _ ht)
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ => continuous_at_time (hb _ _ ht)

theorem Reverses.frontier_invariant (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    {x : E} (hx : x ∈ frontier f.PeriodicInterior)
    {t : ℝ} (ht : 0 ≤ t) : f.run x t ∈ frontier f.PeriodicInterior := by
  let e := hr.step hf hb ht
  have hpre : e ⁻¹' f.Cycles = f.Cycles := by
    ext y
    change f.run y t ∈ f.Cycles ↔ y ∈ f.Cycles
    refine ⟨?_,fun h => hr.forward_cycle hf h ht⟩
    rw [hr.cycles_eq]
    intro h
    have hback := hr.symm.forward_cycle hb h ht
    rwa [(hr.forward y t ht (hf _ _ ht)).2] at hback
  change x ∈ e ⁻¹' frontier (interior f.Cycles)
  rwa [e.preimage_frontier,e.preimage_interior,hpre]

theorem Reverses.frontier_acyclicLimit (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (ha : ∀ x ∈ frontier f.PeriodicInterior, x ∉ f.Cycles)
    {x : E} (hx : x ∈ frontier f.PeriodicInterior) : f.AcyclicLimit x := by
  intro y hy hacc hp
  exact ha _ (isClosed_frontier.mem_of_mapClusterPt hacc
    ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => hr.frontier_invariant hf hb hx ht)) ⟨hy,hp⟩


/-- A scalar separator is negative at zero, positive outside a compact
disk, and vanishes only on periodic points. An enclosing Jordan cycle
gives this property by taking a signed distance. -/
def SeparatesPoles (f : Evolution E) : Prop :=
  ∃ ρ : E → ℝ, Continuous ρ ∧ ρ 0 < 0 ∧
    (∃ R, ∀ x, R < ‖x‖ → 0 < ρ x) ∧ (∀ x, ρ x = 0 → x ∈ f.Cycles)

theorem Reverses.no_inward_frontier (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (ha : ∀ x ∈ frontier f.PeriodicInterior, x ∉ f.Cycles)
    (hs : f.SeparatesPoles) {x : E} (hx : x ∈ frontier f.PeriodicInterior)
    (hin : f.Inward b x) : False := by
  obtain ⟨ρ,hρ,hneg,⟨R,hpos⟩,hz⟩ := hs
  have he : frontier f.PeriodicInterior = frontier b.PeriodicInterior := by
    rw [PeriodicInterior,PeriodicInterior,hr.cycles_eq]
  rcases le_total 0 (ρ x) with h | h
  · have hlate : ∀ᶠ t in atTop, ρ (f.run x t) < 0 :=
      (hρ.continuousAt.tendsto.comp hin.1.2).eventually (gt_mem_nhds hneg)
    obtain ⟨T,hT,hT'⟩ := (hlate.and (eventually_ge_atTop 0)).exists
    have hc := hρ.comp_continuousOn (continuous_run (hf x T hT'))
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' hT' hc
      (show (0 : ℝ) ∈ _ from ⟨hT.le,by simpa [f.start] using h⟩)
    exact ha _ (hr.frontier_invariant hf hb hx ht.1) (hz _ ht')
  · obtain ⟨T,hT,hT'⟩ := ((hin.2.large R).and (eventually_ge_atTop 0)).exists
    have hc := hρ.comp_continuousOn (continuous_run (hb x T hT'))
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hT' hc
      (show (0 : ℝ) ∈ _ from ⟨by simpa [b.start] using h,(hpos _ hT).le⟩)
    exact ha _ (he.symm ▸ hr.symm.frontier_invariant hb hf (he ▸ hx) ht.1) (hz _ ht')

variable [ProperSpace E]

theorem Reverses.frontier_only_origin (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (hn : NoCircuit f b)
    (hs : f.OrderedSections b) (ht : b.OrderedSections f)
    (ha : f.AnalyticReturns) (hi : f.SeparatesPoles) :
    frontier f.PeriodicInterior ⊆ {0} := by
  intro x hx
  change x = 0
  by_contra hx0
  have he : frontier f.PeriodicInterior = frontier b.PeriodicInterior := by
    rw [PeriodicInterior, PeriodicInterior,hr.cycles_eq]
  have ha' : ∀ y ∈ frontier f.PeriodicInterior, y ∉ f.Cycles :=
    fun _ hy => ha.no_frontier_cycles hy
  have hb' : ∀ y ∈ frontier b.PeriodicInterior, y ∉ b.Cycles := by
    rwa [← he,← hr.cycles_eq]
  have hi' : b.SeparatesPoles := by
    unfold SeparatesPoles
    rw [← hr.cycles_eq]
    exact hi
  have hp := hs.limit_connections hr hf hb hx0
    (hr.frontier_acyclicLimit hf hb ha' hx)
  have hm := ht.limit_connections hr.symm hb hf hx0
    (hr.symm.frontier_acyclicLimit hb hf hb' (he ▸ hx))
  rcases hr.joins_poles hf hb hn hx0 hp hm with h | h
  · exact hr.no_inward_frontier hf hb ha' hi hx h
  · exact hr.symm.no_inward_frontier hb hf hb' hi' (he ▸ hx) h

/-- If the periodic interior is nonempty, it fills the punctured
plane. Otherwise every cycle is isolated. -/
theorem Reverses.period_annulus [NormedSpace ℝ E] (hr : Reverses f b)
    (hdim : 1 < Module.rank ℝ E) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hn : NoCircuit f b) (hs : f.OrderedSections b) (ht : b.OrderedSections f)
    (ha : f.AnalyticReturns) (hi : f.Cycles.Nonempty → f.SeparatesPoles) :
    (∀ x, x ≠ 0 → x ∈ f.PeriodicInterior) ∨ (∀ x ∈ f.Cycles, f.IsolatedCycle x) := by
  by_cases hU : f.PeriodicInterior.Nonempty
  · left
    obtain ⟨x,hx⟩ := hU
    have hx' : x ∈ f.Cycles := interior_subset hx
    have hfront := hr.frontier_only_origin hf hb hn hs ht ha (hi ⟨x,hx'⟩)
    let U := f.PeriodicInterior
    have ho : IsOpen U := isOpen_interior
    have hcover : ({0} : Set E)ᶜ ⊆ U ∪ (closure U)ᶜ := by
      intro y hy
      by_cases hy' : y ∈ U
      · exact .inl hy'
      · exact .inr fun hc => hy (hfront (by rw [ho.frontier_eq]; exact ⟨hc,hy'⟩))
    intro y hy
    by_contra hn'
    have hcy := (hcover (mem_compl_singleton_iff.mpr hy)).resolve_left hn'
    have hc := (isConnected_compl_singleton_of_one_lt_rank hdim (0:E)).isPreconnected
    obtain ⟨w,_,hw,hw'⟩ := hc U _ ho isClosed_closure.isOpen_compl hcover
      ⟨x,hx'.1,hx⟩ ⟨y,hy,hcy⟩
    exact hw' (subset_closure hw)
  · right
    intro x hx
    obtain ⟨S⟩ := ha x hx
    exact ((S.dichotomy hx).resolve_left (fun h => hU ⟨x,h⟩)).1

/-- The polynomial finiteness theorem is needed only for isolated
cycles. Orbits are counted as sets, independently of base points. -/
theorem Reverses.period_annulus_finite [NormedSpace ℝ E] (hr : Reverses f b)
    (hdim : 1 < Module.rank ℝ E) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hn : NoCircuit f b) (hs : f.OrderedSections b) (ht : b.OrderedSections f)
    (ha : f.AnalyticReturns) (hi : f.Cycles.Nonempty → f.SeparatesPoles)
    (hfin : (f.Cycle '' {x | f.IsolatedCycle x}).Finite) :
    (∀ x, x ≠ 0 → f.Returns x) ∨
    ((f.Cycle '' f.Cycles).Finite ∧ ∀ x ∈ f.Cycles, f.IsolatedCycle x) := by
  rcases hr.period_annulus hdim hf hb hn hs ht ha hi with h | h
  · exact .inl fun x hx => (show x ∈ f.Cycles from interior_subset (h x hx)).2
  · exact .inr ⟨hfin.subset (image_mono (fun x hx => h x hx)),h⟩

end Plane.Evolution
