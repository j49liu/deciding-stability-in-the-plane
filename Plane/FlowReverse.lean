import Plane.Flow

/-! # Time reversal, first exits, and the compact orientation tests -/

open Set Filter Topology Metric

namespace Plane.Evolution

variable {E : Type*} [NormedAddCommGroup E] {f b : Evolution E}

/-- Forward and backward partial flows undo one another wherever defined. -/
structure Reverses (f b : Evolution E) : Prop where
  forward : ∀ x t, 0 ≤ t → f.live x t →
    b.live (f.run x t) t ∧ b.run (f.run x t) t = x
  backward : ∀ x t, 0 ≤ t → b.live x t →
    f.live (b.run x t) t ∧ f.run (b.run x t) t = x

theorem Reverses.symm (h : Reverses f b) : Reverses b f := ⟨h.backward, h.forward⟩

theorem live_mono {T t : ℝ} {x : E} (hl : f.live x T) (ht : t ∈ Icc 0 T) :
    f.live x t :=
  ((f.existence x t (T-t) ht.1 (sub_nonneg.mpr ht.2)).mp (by simpa using hl)).1

theorem continuous_run {T : ℝ} {x : E} (hl : f.live x T) :
    ContinuousOn (f.run x) (Icc 0 T) :=
  f.continuous.comp (f := fun t => (x,t))
    (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => live_mono hl ht)

/-- The first point at which the trajectory meets the sphere. -/
theorem first_exit {x : E} {r T : ℝ} (hx : ‖x‖ < r) (hT : 0 ≤ T) (hl : f.live x T)
    (hT' : r ≤ ‖f.run x T‖) :
    ∃ s ∈ Icc (0 : ℝ) T, ‖f.run x s‖ = r ∧
      ∀ t ∈ Icc (0 : ℝ) s, ‖f.run x t‖ ≤ r := by
  have hc := (continuous_run hl).norm
  let K := Icc (0 : ℝ) T ∩ (fun t => ‖f.run x t‖) ⁻¹' {r}
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have h0 : ‖f.run x 0‖ ≤ r := by simpa [f.start] using hx.le
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hT hc (show r ∈ _ from ⟨h0,hT'⟩)
  obtain ⟨s,hs,hmin⟩ := hK.exists_isLeast ⟨u,hu,hu'⟩
  have heq : ‖f.run x s‖ = r := hs.2
  refine ⟨s,hs.1,heq,?_⟩
  intro t ht
  by_contra! hgt
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc ht.1
    (hc.mono (Icc_subset_Icc_right (ht.2.trans hs.1.2))) (show r ∈ _ from ⟨h0,hgt.le⟩)
  have hsv := hmin (show v ∈ K from ⟨⟨hv.1,(hv.2.trans ht.2).trans hs.1.2⟩,hv'⟩)
  have hst : s = t := le_antisymm (hsv.trans hv.2) ht.2
  exact hgt.ne (hst ▸ heq.symm)

theorem Reverses.backward_from {x : E} {T t : ℝ} (h : Reverses f b)
    (hl : f.live x T) (ht : t ∈ Icc 0 T) :
    b.run (f.run x T) t = f.run x (T-t) := by
  have hs := sub_nonneg.mpr ht.2
  have ha : f.live x (T-t+t) := by simpa using hl
  have hc := (f.existence _ _ _ hs ht.1).mp ha
  have he := f.evolve _ _ _ hs ht.1 ha
  rw [sub_add_cancel] at he
  rw [he]
  exact (h.forward _ _ ht.1 hc.2).2

/-- Every point on a sphere reaches the exterior of a closed ball. -/
def Exits (g : Evolution E) (r a : ℝ) : Prop :=
  ∀ x : E, ‖x‖ = r → ∃ t : ℝ, 0 ≤ t ∧ g.live x t ∧ a < ‖g.run x t‖

theorem Exits.compact_times [ProperSpace E] {r a : ℝ} (h : b.Exits r a) :
    ∃ times : Finset ℝ, ∀ x : E, ‖x‖ = r →
      ∃ t ∈ times, 0 ≤ t ∧ b.live x t ∧ a < ‖b.run x t‖ := by
  let U (s : ℝ) : Set E := {x | 0 ≤ s ∧ b.live x s ∧ a < ‖b.run x s‖}
  have ho (s : ℝ) : IsOpen (U s) := by
    by_cases h0 : 0 ≤ s
    · have hV : IsOpen {p : E × ℝ | b.live p.1 p.2 ∧ a < ‖b.run p.1 p.2‖} :=
        b.continuous.isOpen_inter_preimage b.domain (isOpen_lt continuous_const continuous_norm)
      simpa [U,h0,preimage] using hV.preimage
        (continuous_id.prodMk (continuous_const (y := s)) : Continuous (fun x : E => (x,s)))
    · simp [U,h0]
  have hcov : sphere (0 : E) r ⊆ ⋃ s, U s :=
    fun x hx => mem_iUnion.mpr (h x (mem_sphere_zero_iff_norm.mp hx))
  obtain ⟨s,hs⟩ := (isCompact_sphere 0 r).elim_finite_subcover U ho hcov
  refine ⟨s,?_⟩
  intro x hx
  obtain ⟨t,ht,ht'⟩ := mem_iUnion₂.mp (hs (mem_sphere_zero_iff_norm.mpr hx))
  exact ⟨t,ht,ht'⟩

/-- Contrapositive of the first-exit limit argument. The reverse escape
times have a finite subcover. Every sufficiently small start stays inside
the sphere up to the last of those times, so no first exit can occur. -/
theorem Reverses.trap_of_exits [ProperSpace E] {r : ℝ} (h : Reverses f b)
    (hr : 0 < r) (he : b.Exits r r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, ‖x‖ < δ → ∀ t : ℝ, 0 ≤ t →
      f.live x t ∧ ‖f.run x t‖ < r := by
  obtain ⟨s,hs⟩ := he.compact_times
  obtain ⟨S,hS⟩ := s.finite_toSet.bddAbove
  obtain ⟨δ,hδ,hshort⟩ := f.small_for_finite_time S hr
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  intro x hx
  obtain ⟨hxδ,hxr⟩ := lt_min_iff.mp hx
  have bound (t : ℝ) (ht : 0 ≤ t) (hl : f.live x t) : ‖f.run x t‖ < r := by
    by_contra! hgt
    obtain ⟨u,hu,hu',hprev⟩ := first_exit hxr ht hl hgt
    have hsu : S < u := lt_of_not_ge fun hus =>
      (hshort x hxδ u ⟨hu.1,hus⟩).2.ne hu'
    obtain ⟨v,hv,hv0,_,hv'⟩ := hs _ hu'
    have hvu := (hS hv).trans hsu.le
    rw [h.backward_from (live_mono hl hu) ⟨hv0,hvu⟩] at hv'
    exact not_lt_of_ge (hprev _ ⟨sub_nonneg.mpr hvu, sub_le_self u hv0⟩) hv'
  intro t ht
  have hl := f.continuation x r (fun u hu hu' => (bound _ hu hu').le) t ht
  exact ⟨hl, bound t ht hl⟩

/-- First part of the backward semiorbit lemma, with boundedness in the
disk and negative-time existence proved simultaneously. -/
theorem Reverses.trapped_of_unstable [ProperSpace E] (h : Reverses f b)
    (hu : ¬ f.LS) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      ∃ x : E, ‖x‖ = r ∧ ∀ t : ℝ, 0 ≤ t → b.live x t ∧ ‖b.run x t‖ ≤ r := by
  unfold LS at hu
  obtain ⟨ε,hu⟩ := not_forall.mp hu
  obtain ⟨he,hbad⟩ := not_imp.mp hu
  refine ⟨ε,he,?_⟩
  intro r hr hre
  have hn : ¬ b.Exits r r := by
    intro hex
    obtain ⟨δ,hδ,hball⟩ := h.trap_of_exits hr hex
    apply hbad
    exact ⟨δ,hδ,fun x hx t ht => ⟨(hball _ hx _ ht).1,(hball _ hx _ ht).2.trans_le hre⟩⟩
  unfold Exits at hn
  push Not at hn
  obtain ⟨x,hx,hstay⟩ := hn
  exact ⟨x,hx,fun t ht => ⟨b.continuation x r hstay t ht,
    hstay _ ht (b.continuation x r hstay t ht)⟩⟩

/-- The backward-exit predicate of Section 11.2. -/
def SmallExits (b : Evolution E) : Prop :=
  ∀ n : ℕ, ∃ q : ℚ, (0 : ℝ) < q ∧ (q : ℝ) < 1/(n+1) ∧ b.Exits q (2*q)

theorem Reverses.ls_of_smallExits [ProperSpace E] (h : Reverses f b) (he : b.SmallExits) :
    f.LS := by
  by_contra hn
  obtain ⟨ε,hε,htrap⟩ := h.trapped_of_unstable hn
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨q,hq,hq',hex⟩ := he n
  obtain ⟨x,hx,hx'⟩ := htrap q hq (hq'.trans hn).le
  obtain ⟨t,ht,_,ht'⟩ := hex x hx
  linarith [(hx' _ ht).2]

theorem Reverses.exits_of_stable_attraction [ProperSpace E] (h : Reverses f b)
    {r a : ℝ} (hr : 0 < r) (hs : f.LS) (ha : ∀ x : E, ‖x‖ ≤ a → f.Attracted x) :
    b.Exits r a := by
  obtain ⟨n,hn⟩ := f.enters_nat hs ha hr
  intro x hx
  by_contra! hstay
  have hl := b.continuation x a hstay (n+1) (by positivity)
  have hb := hn _ (hstay _ (by positivity) hl)
  have hc := (h.backward _ _ (by positivity) hl).2
  exact (hb.2.trans_eq hx.symm).ne (congrArg norm hc)

theorem Reverses.smallExits_of_las [ProperSpace E] (h : Reverses f b) (ha : f.LAS) :
    b.SmallExits := by
  obtain ⟨hs,δ,hδ,ha⟩ := ha
  intro n
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (0 : ℝ) < min ((1 : ℝ)/(n+1)) (δ/2) by positivity)
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hq'
  exact ⟨q,hq,hu,h.exits_of_stable_attraction hq hs (fun x hx => ha x (by linarith))⟩

/-- No backward step can send a closed disk in the basin of a stable
equilibrium into its interior. The contradiction uses uniform forward
attraction of all the backward iterates. -/
theorem Reverses.not_backward_entry [ProperSpace E] [NormedSpace ℝ E] [Nontrivial E]
    (h : Reverses f b) (hg : f.GAS) {T : ℝ} (hT : 0 < T) : ¬ b.Enters 1 1 T := by
  intro he
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hnorm := mem_sphere_zero_iff_norm.mp hx
  obtain ⟨N,hN⟩ := f.uniform_on_compact (isCompact_closedBall 0 1) hg.1
    (fun z _ => hg.2 z) zero_lt_one
  obtain ⟨n,hn⟩ := exists_nat_gt (N/T)
  have htime := (div_lt_iff₀ hT).mp hn
  have hb := b.repeat_entry hT.le he n x hnorm.le
  have hc := (hN _ htime.le _ (mem_closedBall_zero_iff.mpr hb.2)).2
  rw [(h.backward _ _ (by positivity) hb.1).2,hnorm] at hc
  exact lt_irrefl _ hc

theorem gas_enters_unit [ProperSpace E] (h : f.GAS) :
    ∃ n : ℕ, f.Enters 1 1 (n+1) :=
  f.enters_nat h.1 (fun z _ => h.2 z) zero_lt_one

theorem Reverses.orientation [ProperSpace E] [NormedSpace ℝ E] [Nontrivial E]
    (h : Reverses f b) (either : f.GAS ∨ b.GAS) :
    f.GAS ↔ ∃ n : ℕ, f.Enters 1 1 (n+1) := by
  refine ⟨gas_enters_unit,?_⟩
  rintro ⟨n,hn⟩
  exact either.resolve_right fun hb => h.symm.not_backward_entry hb (by positivity) hn

end Plane.Evolution
