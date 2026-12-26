import Plane.SectorCompact
import Plane.Orbit
import Plane.CycleOpen

/-!
# Arcs inside sectors and approximation at an invariant boundary

A moving trajectory cannot meet an equilibrium in finite time.
A sector arc therefore remains in one element of the open cover.
For a locally invariant boundary we use a first contact argument
and continuous dependence on a compact time interval.
-/
noncomputable section
namespace Plane.Sector
open Evolution Filter Set Topology

variable {f d b : Evolution ℂ} {F : ℂ → ℂ} {R T : ℝ} {x : ℂ}

theorem stationary (hf : f.Solves F) (hl : LocallyLipschitz F) (hw : f.ForwardComplete)
    (hx : F x = 0) (ht : 0 ≤ T) : f.run x T = x := by
  have h₁ : ODE.Solves F x (f.run x) :=
    ⟨f.start x, fun t h => (hf x t h (hw x t h)).hasDerivWithinAt⟩
  have h₂ : ODE.Solves F x (fun _ => x) := by
    refine ⟨rfl, fun t _ => ?_⟩
    simpa only [hx] using (hasDerivAt_const t x).hasDerivWithinAt (s := Ici (0:ℝ))
  exact h₁.unique h₂ hl (mem_Ici.mpr ht)

theorem moving (hr : f.Reverses d) (hf : f.Solves F) (hl : LocallyLipschitz F)
    (hw : f.ForwardComplete) (ht : 0 ≤ T) (hx : f.run x T ≠ x) :
    ∀ t ∈ Icc 0 T, F (f.run x t) ≠ 0 := by
  intro t h he
  let z := f.run x t
  have hz : f.run z t = z := stationary hf hl hw he h.1
  have h₁ : d.run z t = z := by
    simpa only [hz] using (hr.forward z t h.1 (hw z t h.1)).2
  have h₂ : d.run z t = x := (hr.forward x t h.1 (hw x t h.1)).2
  have hzx : z = x := h₁.symm.trans h₂
  exact hx (stationary hf hl hw (by rwa [← hzx]) ht)

theorem arc_cover {ι : Type} (S : ι → Set ℂ) (ho : ∀ i, IsOpen (S i))
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hc : ∀ z, ‖z‖ < R → F z ≠ 0 → ∃ i, z ∈ S i)
    (hr : f.Reverses d) (hf : f.Solves F) (hl : LocallyLipschitz F) (hw : f.ForwardComplete)
    {x : ℂ} {T : ℝ} (ht : 0 ≤ T) (hb : ∀ t ∈ Icc 0 T, ‖f.run x t‖ < R)
    (hx : f.run x T ≠ x) : ∃ i, ∀ t ∈ Icc 0 T, f.run x t ∈ S i := by
  have hm := moving hr hf hl hw ht hx
  have hcov (t : ℝ) (h : t ∈ Icc 0 T) := hc _ (hb t h) (hm t h)
  obtain ⟨i,hi⟩ := hcov 0 (left_mem_Icc.mpr ht)
  let K := f.run x '' Icc 0 T
  have hK : IsPreconnected K := isPreconnected_Icc.image _ (continuous_run (hw x T ht))
  have hs : K ⊆ S i := by
    apply hK.subset_of_closure_inter_subset (ho i)
      ⟨_, ⟨0, left_mem_Icc.mpr ht, rfl⟩, hi⟩
    rintro _ ⟨hz, t, h, rfl⟩
    obtain ⟨j,hj⟩ := hcov t h
    by_cases hij : i = j
    · exact hij.symm ▸ hj
    obtain ⟨z,hzj,hzi⟩ := mem_closure_iff.mp hz _ (ho j) hj
    exact False.elim (Set.disjoint_left.mp (hd hij) hzi hzj)
  exact ⟨i,fun t h => hs ⟨t,h,rfl⟩⟩


variable {S V : Set ℂ}

theorem open_tracks (hw : f.ForwardComplete) (ho : IsOpen V) (T : ℝ) :
    IsOpen (Tracks f V T) := by
  have h : IsOpen {p : ℂ × ℝ | f.live p.1 p.2 ∧ f.run p.1 p.2 ∈ V} :=
    f.continuous.isOpen_inter_preimage f.domain ho
  convert Cycle.compact_open (P := fun x t => f.live x t ∧ f.run x t ∈ V)
    (isCompact_Icc (a := 0) (b := T)) h using 1
  ext y
  exact ⟨fun hy t ht => ⟨hw y _ ht.1, hy t ht⟩, fun hy t ht => (hy t ht).2⟩

/-- Only local invariance in the reverse direction is needed. The open
region V may omit the origin and all other sector boundaries. -/
def InvariantBoundary (d : Evolution ℂ) (S V : Set ℂ) : Prop :=
  ∀ z ∈ frontier S, z ∈ V → ∀ᶠ t in 𝓝[>] (0:ℝ), d.run z t ∈ frontier S

theorem InvariantBoundary.tracks (h : InvariantBoundary d S V)
    (hr : f.Reverses d) (hw : f.ForwardComplete) (ho : IsOpen S)
    (ht : 0 ≤ T) (hx : x ∈ S) (hv : x ∈ Tracks f V T) : x ∈ Tracks f S T := by
  let K := Icc (0:ℝ) T ∩ f.run x ⁻¹' frontier S
  have hc := continuous_run (hw x T ht)
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier) inter_subset_left
  have hz : ¬ K.Nonempty := by
    intro hn
    obtain ⟨a,ha,hmin⟩ := hk.exists_isLeast hn
    have hpos : 0 < a := by
      refine lt_of_le_of_ne ha.1.1 ?_
      intro h'
      have h₀ : f.run x a ∈ S := by rw [← h', f.start]; exact hx
      exact ha.2.2 (mem_interior_iff_mem_nhds.mpr (ho.mem_nhds h₀))
    obtain ⟨t, hb, h'⟩ := ((h _ ha.2 (hv _ ha.1)).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT hpos))).exists
    rw [hr.backward_from (hw x a hpos.le) ⟨h'.1.le,h'.2.le⟩] at hb
    have hm : a-t ∈ K := ⟨⟨sub_nonneg.mpr h'.2.le, (sub_le_self a h'.1.le).trans ha.1.2⟩, hb⟩
    exact (not_lt_of_ge (hmin hm)) (sub_lt_self _ h'.1)
  have hu := isPreconnected_Icc.image _ hc
  have hs : f.run x '' Icc 0 T ⊆ S := by
    apply hu.subset_of_closure_inter_subset ho ⟨x,⟨0,left_mem_Icc.mpr ht,f.start x⟩,hx⟩
    rintro _ ⟨h₁,t,h₂,rfl⟩
    by_contra h'
    exact hz ⟨t,h₂,h₁,fun hi => h' (interior_subset hi)⟩
  exact fun t h' => hs ⟨t,h',rfl⟩

theorem InvariantBoundary.approximable (h : InvariantBoundary d S V)
    (hr : f.Reverses d) (hw : f.ForwardComplete) (ho : IsOpen S) (hV : IsOpen V)
    (ht : 0 ≤ T) (hx : x ∈ closure S) (hv : x ∈ Tracks f V T) :
    x ∈ closure (Tracks f S T) := by
  refine closure_mono (s := Tracks f V T ∩ S) ?_
    ((open_tracks hw hV T).inter_closure ⟨hv, hx⟩)
  exact fun _ hy => h.tracks hr hw ho ht hy.2 hy.1

theorem Accessible.of_invariant_boundary (h : InvariantBoundary d S V)
    (hr : f.Reverses d) (hw : f.ForwardComplete) (ho : IsOpen S) (hV : IsOpen V)
    (hx : x ∈ closure S) (hv : ∀ t, 0 ≤ t → f.run x t ∈ V) : Accessible f S x :=
  fun _ ht => h.approximable hr hw ho hV ht hx (fun t hs => hv t hs.1)

theorem Accessible.of_local_invariance (hr : f.Reverses d) (hw : f.ForwardComplete)
    (ho : IsOpen S) (hx : x ∈ closure S)
    (hv : ∀ t, 0 ≤ t → ∀ᶠ z in 𝓝 (f.run x t), z ∈ frontier S →
      ∀ᶠ u in 𝓝[>] (0:ℝ), d.run z u ∈ frontier S) : Accessible f S x := by
  let V := {z | z ∈ frontier S → ∀ᶠ u in 𝓝[>] (0:ℝ), d.run z u ∈ frontier S}
  have h : InvariantBoundary d S (interior V) :=
    fun _ hz h' => (show _ ∈ V from interior_subset h') hz
  exact Accessible.of_invariant_boundary h hr hw ho isOpen_interior hx
    (fun t ht => mem_interior_iff_mem_nhds.mpr (hv t ht))

theorem Accessible.of_interior (h : ∀ t, 0 ≤ t → f.run x t ∈ S) : Accessible f S x :=
  fun _ _ => subset_closure (fun t ht => h t ht.1)

end Plane.Sector
