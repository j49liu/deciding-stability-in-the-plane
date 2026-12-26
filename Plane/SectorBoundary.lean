import Plane.SectorCriterion

/-!
# Interior and boundary half-orbits

A trajectory in the closed sector cannot have a transverse contact
at a positive time. At every remaining boundary contact, two-sided
invariance makes the contact times open. Connectedness then gives
a dichotomy on every sufficiently late interval.
-/
noncomputable section
namespace Plane.Sector
open Evolution Filter Set Topology

/-- Invariance is required in both time directions at every nearby
frontier point. The time interval can depend on that point. -/
def LocalInvariant (b d : Evolution ℂ) (S : Set ℂ) (z : ℂ) : Prop :=
  ∀ᶠ y in 𝓝 z, y ∈ frontier S →
    (∀ᶠ t in 𝓝[>] (0:ℝ), b.run y t ∈ frontier S) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), d.run y t ∈ frontier S)

/-- A differentiable supporting function with nonzero normal velocity. -/
def TransverseAt (B : ℂ → ℂ) (S : Set ℂ) (z : ℂ) : Prop :=
  ∃ L : ℂ → ℝ, DifferentiableAt ℝ L z ∧ L z = 0 ∧
    (∀ᶠ y in 𝓝 z, y ∈ closure S → 0 ≤ L y) ∧ fderiv ℝ L z (B z) ≠ 0

def Classified (b d : Evolution ℂ) (B : ℂ → ℂ) (S : Set ℂ) (r : ℝ) : Prop :=
  ∀ z ∈ frontier S, z ≠ 0 → ‖z‖ < r →
    LocalInvariant b d S z ∨ TransverseAt B S z

def HalfOrbit (b d : Evolution ℂ) (S : Set ℂ) (r : ℝ) : Prop :=
  ∃ x, x ≠ 0 ∧ b.Attracted x ∧ b.HasDirection x ∧
    (∀ t, 0 ≤ t → ‖b.run x t‖ < r) ∧
    ((∀ t, 0 ≤ t → b.run x t ∈ S) ∨
     (∀ t, 0 ≤ t → b.run x t ∈ frontier S ∧ LocalInvariant b d S (b.run x t)))

variable {b d : Evolution ℂ} {B : ℂ → ℂ} {S : Set ℂ} {x : ℂ} {t T r R : ℝ}

theorem not_transverse_of_stays (ha : ∀ u, 0 ≤ u → b.run x u ∈ closure S)
    (hw : b.ForwardComplete) (hb : b.Solves B) (ht : 0 < t) :
    ¬ TransverseAt B S (b.run x t) := by
  rintro ⟨L,hd,hz,hL,hn⟩
  have hc := hb x t ht.le (hw _ _ ht.le)
  have hm : IsLocalMin (L ∘ b.run x) t := by
    change ∀ᶠ u in 𝓝 t, L (b.run x t) ≤ L (b.run x u)
    rw [hz]
    filter_upwards [hc.continuousAt.tendsto.eventually hL, lt_mem_nhds ht] with u hu hp
    exact hu (ha u hp.le)
  exact hn (hm.hasDerivAt_eq_zero (hd.hasFDerivAt.comp_hasDerivAt t hc))

theorem LocalInvariant.open_times (h : LocalInvariant b d S (b.run x t))
    (hr : b.Reverses d) (hw : b.ForwardComplete)
    (ht : 0 < t) (hf : b.run x t ∈ frontier S) :
    ∀ᶠ u in 𝓝 t, b.run x u ∈ frontier S := by
  obtain ⟨h₁,h₂⟩ := h.self_of_nhds hf
  obtain ⟨a,ha,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h₁
  obtain ⟨c,hc,hv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h₂
  have ha' : 0 < a := ha
  have hc' : 0 < c := hc
  filter_upwards [Ioo_mem_nhds (sub_lt_self t hc') (lt_add_of_pos_right t ha'),
    lt_mem_nhds ht] with u hu' hp
  rcases lt_trichotomy t u with htu|rfl|hut
  · have hs : 0 < u - t := sub_pos.mpr htu
    have he := b.evolve x t (u-t) ht.le hs.le (hw _ _ (add_nonneg ht.le hs.le))
    rw [add_sub_cancel] at he
    rw [he]
    exact hu ⟨hs, by linarith [hu'.2]⟩
  · exact hf
  · have hs : 0 < t-u := sub_pos.mpr hut
    have he := hr.backward_from (hw x t ht.le)
      (show t-u ∈ Icc 0 t from ⟨hs.le,sub_le_self _ hp.le⟩)
    rw [sub_sub_cancel] at he
    rw [← he]
    exact hv ⟨hs, by linarith [hu'.1]⟩

theorem Classified.dichotomy (h : Classified b d B S r)
    (hr : b.Reverses d) (hw : b.ForwardComplete) (hb : b.Solves B)
    (ho : IsOpen S) (hx : x ≠ 0) (ha : ∀ u, 0 ≤ u → b.run x u ∈ closure S)
    (hT : 0 ≤ T) (hs : ∀ t, T < t → ‖b.run x t‖ < r) :
    (∀ t, T < t → b.run x t ∈ S) ∨
      ∀ t, T < t → b.run x t ∈ frontier S ∧ LocalInvariant b d S (b.run x t) := by
  have hi (u : ℝ) (hu : T < u) (hf : b.run x u ∈ frontier S) :
      LocalInvariant b d S (b.run x u) :=
    (h _ hf (hr.nonzero hx (hT.trans hu.le) (hw _ _ (hT.trans hu.le))) (hs _ hu)).resolve_right
      (not_transverse_of_stays ha hw hb (hT.trans_lt hu))
  let U := interior (b.run x ⁻¹' S)
  let V := interior (b.run x ⁻¹' frontier S)
  have hc : Ioi T ⊆ U ∪ V := by
    intro u hu
    have hp := hT.trans_lt (show T < u from hu)
    by_cases he : b.run x u ∈ S
    · exact .inl (mem_interior_iff_mem_nhds.mpr
        ((hb x u hp.le (hw _ _ hp.le)).continuousAt.preimage_mem_nhds (ho.mem_nhds he)))
    have hf : b.run x u ∈ frontier S :=
      ⟨ha u hp.le,fun h' => he (interior_subset h')⟩
    exact .inr (mem_interior_iff_mem_nhds.mpr ((hi u hu hf).open_times hr hw hp hf))
  by_cases hu : (Ioi T ∩ U).Nonempty
  · left
    intro u htu
    rcases hc htu with hu'|hv
    · exact interior_subset (s := b.run x ⁻¹' S) hu'
    obtain ⟨w,_,hw₁,hw₂⟩ := isPreconnected_Ioi U V isOpen_interior isOpen_interior
      hc hu ⟨u,htu,hv⟩
    have hf : b.run x w ∈ frontier S := interior_subset (s := b.run x ⁻¹' frontier S) hw₂
    have hg : b.run x w ∈ S := interior_subset (s := b.run x ⁻¹' S) hw₁
    exact False.elim (hf.2 (mem_interior_iff_mem_nhds.mpr (ho.mem_nhds hg)))
  right
  intro u htu
  have hv : u ∈ V := (hc htu).resolve_left fun hu' => hu ⟨u,htu,hu'⟩
  have hf : b.run x u ∈ frontier S := interior_subset (s := b.run x ⁻¹' frontier S) hv
  exact ⟨hf,hi _ htu hf⟩

theorem Classified.halfOrbit_of_stays (hc : Classified b d B S r) (hp : 0 < r)
    (hr : b.Reverses d) (hw : b.ForwardComplete) (hb : b.Solves B)
    (ho : IsOpen S) (hx : x ≠ 0) (ht : b.Attracted x) (hd' : b.HasDirection x)
    (ha : ∀ u, 0 ≤ u → b.run x u ∈ closure S) : HalfOrbit b d S r := by
  obtain ⟨w,hw',hd⟩ := hd'
  obtain ⟨T,hs⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and (ht.small hp))
  have hT := (hs T le_rfl).1
  have hh := hc.dichotomy hr hw hb ho hx ha hT (fun t h => (hs t h.le).2)
  obtain ⟨u,hu⟩ := exists_gt T
  have h₀ := hT.trans hu.le
  have h₁ (t : ℝ) (ht : 0 ≤ t) : T < u+t := hu.trans_le (le_add_of_nonneg_right ht)
  have he (t : ℝ) (ht : 0 ≤ t) : b.run (b.run x u) t = b.run x (u+t) :=
    (b.evolve x u t h₀ ht (hw _ _ (add_nonneg h₀ ht))).symm
  refine ⟨_,hr.nonzero hx h₀ (hw _ _ h₀),Ray.attracted_after ht h₀,
    ⟨w,hw',(hd.comp (tendsto_atTop_add_const_left _ u tendsto_id)).congr' ?_⟩,?_,?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
    simp only [Function.comp_apply,id,Directions,he t ht']
  · intro t ht'
    rw [he t ht']
    exact (hs _ (h₁ t ht').le).2
  · rcases hh with h|h
    · left
      intro t ht'
      rw [he t ht']
      exact h _ (h₁ t ht')
    · right
      intro t ht'
      rw [he t ht']
      exact h _ (h₁ t ht')

theorem Tail.halfOrbit (h : Tail b S) (hc : Classified b d B S r) (hp : 0 < r)
    (hr : b.Reverses d) (hw : b.ForwardComplete) (hb : b.Solves B)
    (ho : IsOpen S) : HalfOrbit b d S r := by
  obtain ⟨x,hx,ha,ht,hd⟩ := h
  exact hc.halfOrbit_of_stays hp hr hw hb ho hx ht hd (fun _ h => ha.stays hw h)

theorem HalfOrbit.tail (h : HalfOrbit b d S r) (hr : b.Reverses d)
    (hw : b.ForwardComplete) (ho : IsOpen S) : Tail b S := by
  obtain ⟨x,hx,ht,hd,_,hh⟩ := h
  refine ⟨x,hx,?_,ht,hd⟩
  rcases hh with h|h
  · exact Accessible.of_interior h
  have hf := (h 0 le_rfl).1
  rw [b.start] at hf
  refine Accessible.of_local_invariance hr hw ho hf.1 ?_
  intro t ht'
  filter_upwards [(h t ht').2] with z hz hz'
  exact (hz hz').2

theorem Side.tail_iff (D : Side b S R) (ho : IsOpen S) (hp : 0 < r)
    (hc : Classified b D.d D.B S r) : Tail b S ↔ HalfOrbit b D.d S r :=
  ⟨fun h => h.halfOrbit hc hp D.reverse D.complete D.solves ho,
    fun h => h.tail D.reverse D.complete ho⟩

/-- Under the boundary classification a trajectory in the closed
sector suffices. Accessibility and a limiting direction both follow. -/
theorem Side.closed_iff (D : Side b S R) (ho : IsOpen S) (hR : 0 < R) (hp : 0 < r)
    (hc : Classified b D.d D.B S r) :
    Tail b S ↔ ∃ x, x ≠ 0 ∧ b.Attracted x ∧ ∀ t, 0 ≤ t → b.run x t ∈ closure S := by
  constructor
  · rintro ⟨x,hx,ha,ht,_⟩
    exact ⟨x,hx,ht,fun _ h => ha.stays D.complete h⟩
  rintro ⟨x,hx,ht,ha⟩
  obtain ⟨T,hs⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and (ht.small hR))
  have hT := (hs T le_rfl).1
  have hn := D.reverse.nonzero hx hT (D.complete x T hT)
  have ht' := Ray.attracted_after ht hT
  have hstay (u : ℝ) (hu : 0 ≤ u) :
      b.run (b.run x T) u ∈ closure S ∧ ‖b.run (b.run x T) u‖ < R := by
    rw [← b.evolve x T u hT hu (D.complete _ _ (add_nonneg hT hu))]
    exact ⟨ha _ (add_nonneg hT hu),(hs _ (le_add_of_nonneg_right hu)).2⟩
  have hd := direction D.reverse D.solves D.analytic hn ht' D.curve D.unit
    (fun t h => D.excluded _ (hstay t h.le).1 (D.reverse.nonzero hn h.le (ht'.1 _ h.le))
      (hstay t h.le).2)
  exact (D.tail_iff ho hp hc).mpr
    (hc.halfOrbit_of_stays hp D.reverse D.complete D.solves ho hn ht' hd
      (fun t h => (hstay t h).1))

variable {ι : Type} [Finite ι] {f : Evolution ℂ} {F : ℂ → ℂ}

/-- Each sector may have its own radius of boundary classification. -/
theorem unstable_iff_halfOrbit (P : ι → Piece F R) (hR : 0 < R)
    (hd : Pairwise (fun i j => Disjoint (P i).S (P j).S))
    (hc : ∀ z, ‖z‖ < R → F z ≠ 0 → ∃ i, z ∈ (P i).S)
    (hr : f.Reverses d) (hf : f.Solves F) (hl : LocallyLipschitz F)
    (hw : f.ForwardComplete) {ρ : ι → ℝ} (hp : ∀ i, 0 < ρ i)
    (hb : ∀ i, Classified (P i).b (P i).side.d (P i).side.B (P i).S (ρ i)) :
    ¬ f.LS ↔ ∃ i, HalfOrbit (P i).b (P i).side.d (P i).S (ρ i) := by
  rw [unstable_iff P hR hd hc hr hf hl hw]
  exact exists_congr fun i => (P i).side.tail_iff (P i).isOpen (hp i) (hb i)

theorem unstable_iff_closed (P : ι → Piece F R) (hR : 0 < R)
    (hd : Pairwise (fun i j => Disjoint (P i).S (P j).S))
    (hc : ∀ z, ‖z‖ < R → F z ≠ 0 → ∃ i, z ∈ (P i).S)
    (hr : f.Reverses d) (hf : f.Solves F) (hl : LocallyLipschitz F)
    (hw : f.ForwardComplete) {ρ : ι → ℝ} (hp : ∀ i, 0 < ρ i)
    (hb : ∀ i, Classified (P i).b (P i).side.d (P i).side.B (P i).S (ρ i)) :
    ¬ f.LS ↔ ∃ i x, x ≠ 0 ∧ (P i).b.Attracted x ∧
      ∀ t, 0 ≤ t → (P i).b.run x t ∈ closure (P i).S := by
  rw [unstable_iff P hR hd hc hr hf hl hw]
  exact exists_congr fun i => (P i).side.closed_iff (P i).isOpen hR (hp i) (hb i)

end Plane.Sector
