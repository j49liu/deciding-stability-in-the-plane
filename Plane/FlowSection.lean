import Plane.FlowPeriodic

/-!
# Ordered cross sections and the Poincaré–Bendixson step

The geometric hypotheses are a short transverse segment through each
regular point, a bounded-time projection from its flow box, and ordering
of successive crossings on each nonperiodic orbit. We deduce that a
regular orbit contained in a periodic-orbit-free limit set cannot
accumulate at a regular point in either time direction.
-/

open Set Filter Metric Topology

namespace Plane.Evolution

variable {E : Type*} [NormedAddCommGroup E] {f b : Evolution E} {z : E}

/-- A local flow box, retaining only the section coordinate and the
bound on the time needed to project onto the section. -/
structure Section (f b : Evolution E) (z : E) where
  carrier : Set E
  tube : Set E
  coord : E → ℝ
  bound : ℝ
  center : z ∈ carrier
  neighborhood : ∀ y ∈ carrier, tube ∈ 𝓝 y
  continuous : ∀ y ∈ carrier, ContinuousAt coord y
  injective : carrier.InjOn coord
  project : ∀ y ∈ tube, ∃ t ∈ Icc (0 : ℝ) bound,
    (f.run y t ∈ carrier ∧ coord (f.run y t) = coord y) ∨
    (b.run y t ∈ carrier ∧ coord (b.run y t) = coord y)

def Section.Ordered (S : Section f b z) (x : E) : Prop :=
  MonotoneOn (S.coord ∘ f.run x) {t | 0 ≤ t ∧ f.run x t ∈ S.carrier} ∨
  AntitoneOn (S.coord ∘ f.run x) {t | 0 ≤ t ∧ f.run x t ∈ S.carrier}

/-- The local hypotheses from the flow box theorem and Jordan separation. -/
def OrderedSections (f b : Evolution E) : Prop :=
  ∀ z, z ≠ 0 → ∃ S : Section f b z, ∀ x, ¬ f.Returns x → S.Ordered x

namespace Section

def symm (S : Section f b z) : Section b f z where
  carrier := S.carrier
  tube := S.tube
  coord := S.coord
  bound := S.bound
  center := S.center
  neighborhood := S.neighborhood
  continuous := S.continuous
  injective := S.injective
  project := by
    intro y hy
    obtain ⟨t,ht,h⟩ := S.project y hy
    exact ⟨t,ht,h.symm⟩

theorem visits (S : Section f b z) (hr : Reverses f b) (hf : f.ForwardComplete)
    {x y : E} (hy : y ∈ S.carrier) (h : MapClusterPt y atTop (f.run x))
    {P : ℝ → Prop} (hp : ∀ᶠ a in 𝓝 (S.coord y), P a) (T : ℝ) :
    ∃ t, T ≤ t ∧ 0 ≤ t ∧ f.run x t ∈ S.carrier ∧ P (S.coord (f.run x t)) := by
  have hnear : ∀ᶠ w in 𝓝 y, w ∈ S.tube ∧ P (S.coord w) :=
    (eventually_mem_set.mpr (S.neighborhood _ hy)).and ((S.continuous _ hy).eventually hp)
  obtain ⟨s,hs,hsu,hsp⟩ := frequently_atTop.mp (h.frequently hnear)
    (max T 0 + max S.bound 0)
  have ht0 : 0 ≤ s := by linarith [le_max_right T 0, le_max_right S.bound 0]
  obtain ⟨u,hu,hfwd | hbwd⟩ := S.project (f.run x s) hsu
  · have htime := add_nonneg ht0 hu.1
    refine ⟨s+u,by linarith [hu.1,le_max_left T 0,le_max_right S.bound 0],htime,?_⟩
    rw [f.evolve x s u ht0 hu.1 (hf _ _ htime), hfwd.2]
    exact ⟨hfwd.1,hsp⟩
  · have hus : u ≤ s := by linarith [hu.2,le_max_right T 0,le_max_left S.bound 0]
    refine ⟨s-u,by linarith [hu.2,le_max_left T 0,le_max_left S.bound 0],sub_nonneg.mpr hus,?_⟩
    rw [← hr.backward_from (hf _ _ ht0) (show u ∈ Icc (0:ℝ) s from ⟨hu.1,hus⟩), hbwd.2]
    exact ⟨hbwd.1,hsp⟩

/-- Arbitrarily late crossings near two distinct points would violate
the monotonicity in one direction or the other. -/
theorem unique_cluster (S : Section f b z) (hr : Reverses f b)
    (hf : f.ForwardComplete) {x : E} (ho : S.Ordered x)
    {u v : E} (hu : u ∈ S.carrier) (hv : v ∈ S.carrier)
    (ha : MapClusterPt u atTop (f.run x)) (hb : MapClusterPt v atTop (f.run x)) :
    u = v := by
  have block : ∀ a b, a ∈ S.carrier → b ∈ S.carrier →
      MapClusterPt a atTop (f.run x) → MapClusterPt b atTop (f.run x) →
      ¬ S.coord a < S.coord b := by
    intro a b hsa hsb hca hcb hab
    obtain ⟨m,ham,hmb⟩ := exists_between hab
    have hleft := S.visits hr hf hsa hca (gt_mem_nhds ham)
    have hright := S.visits hr hf hsb hcb (lt_mem_nhds hmb)
    rcases ho with ho | ho
    · obtain ⟨t,_,ht,ht',htm⟩ := hright 0
      obtain ⟨s,hts,hs,hs',hsm⟩ := hleft t
      exact (not_le_of_gt (hsm.trans htm)) (ho ⟨ht,ht'⟩ ⟨hs,hs'⟩ hts)
    · obtain ⟨t,_,ht,ht',htm⟩ := hleft 0
      obtain ⟨s,hts,hs,hs',hsm⟩ := hright t
      exact (not_le_of_gt (htm.trans hsm)) (ho ⟨ht,ht'⟩ ⟨hs,hs'⟩ hts)
  exact S.injective hu hv (le_antisymm (le_of_not_gt (block v u hv hu hb ha))
    (le_of_not_gt (block u v hu hv ha hb)))

/-- Recurrence near a section produces two crossings at distinct times. -/
theorem twice (S : Section f b z) (hr : Reverses f b) (hf : f.ForwardComplete)
    {y : E} (h : MapClusterPt z atTop (f.run y)) :
    ∃ t s, 0 ≤ t ∧ t < s ∧ f.run y t ∈ S.carrier ∧ f.run y s ∈ S.carrier := by
  have hv := S.visits hr hf S.center h (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨t,_,ht,ht',_⟩ := hv 0
  obtain ⟨s,hs,_,hs',_⟩ := hv (t+1)
  exact ⟨t,s,ht,by linarith,ht',hs'⟩

end Section


/-- No nonzero point of the forward limit set has a positive return. -/
def AcyclicLimit (f : Evolution E) (x : E) : Prop :=
  ∀ y, y ≠ 0 → MapClusterPt y atTop (f.run x) → ¬ f.Returns y

variable [ProperSpace E]

theorem OrderedSections.limit_connections (hs : f.OrderedSections b)
    (hr : Reverses f b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    {x : E} (hx : x ≠ 0) (ha : f.AcyclicLimit x) : f.LimitConnections b x := by
  intro y hy hy'
  have hnx : ¬ f.Returns x := fun h => ha x hx h.cluster h
  have hny := ha y hy hy'
  constructor
  · rcases hf.pole_or_cluster y with h | ⟨z,hz,hacc⟩
    · exact h
    obtain ⟨S,ho⟩ := hs z hz
    obtain ⟨t,s,ht,hts,h1,h2⟩ := S.twice hr hf hacc
    have hsp := ht.trans hts.le
    have heq := S.unique_cluster hr hf (ho _ hnx) h1 h2
      (hf.cluster_forward hy' ht) (hf.cluster_forward hy' hsp)
    exact (hny (hr.returns_of_twice ht hts (hf _ _ hsp) heq)).elim
  · rcases hb.pole_or_cluster y with h | ⟨z,hz,hacc⟩
    · exact h
    obtain ⟨S,ho⟩ := hs z hz
    obtain ⟨t,s,ht,hts,h1,h2⟩ := S.symm.twice hr.symm hb hacc
    have hsp := ht.trans hts.le
    have heq := S.unique_cluster hr hf (ho _ hnx) h1 h2
      (hr.cluster_backward hf hb hy' ht) (hr.cluster_backward hf hb hy' hsp)
    exact (hny ((hr.returns_iff y).mpr (hr.symm.returns_of_twice ht hts (hb _ _ hsp) heq))).elim

theorem Reverses.two_poles_of_sections (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (hn : NoCircuit f b)
    (hs : f.OrderedSections b) (ht : b.OrderedSections f) (ha : f.Acyclic) :
    (f.GAS ∧ ∀ x, x ≠ 0 → f.Inward b x) ∨ (b.GAS ∧ ∀ x, x ≠ 0 → b.Inward f x) :=
  hr.two_poles hf hb hn
    (fun _ hx => hs.limit_connections hr hf hb hx (fun y hy _ => ha y hy))
    (fun _ hx => ht.limit_connections hr.symm hb hf hx
      (fun y hy _ => (hr.acyclic_iff.mp ha) y hy))

/-- The equivalence used in the polynomial oracle reduction. -/
theorem Reverses.acyclic_iff_gas (hr : Reverses f b)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (hn : NoCircuit f b)
    (hs : f.OrderedSections b) (ht : b.OrderedSections f) :
    f.Acyclic ↔ f.GAS ∨ b.GAS := by
  constructor
  · intro ha
    exact (hr.two_poles_of_sections hf hb hn hs ht ha).imp And.left And.left
  · exact Or.rec GAS.acyclic (fun h => hr.acyclic_iff.mpr h.acyclic)

theorem Reverses.orientation_of_sections [NormedSpace ℝ E] [Nontrivial E]
    (hr : Reverses f b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hn : NoCircuit f b) (hs : f.OrderedSections b) (ht : b.OrderedSections f)
    (ha : f.Acyclic) : f.GAS ↔ ∃ n : ℕ, f.Enters 1 1 (n+1) :=
  hr.orientation ((hr.acyclic_iff_gas hf hb hn hs ht).mp ha)

end Plane.Evolution
