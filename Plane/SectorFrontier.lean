import Plane.SectorFan

/-!
# The two sectors incident to an analytic arm

Approach a boundary angle from inside its sector on the same circle.
Conversely every limit of interior directions has a lift to the closed
angle interval. At the distinguished slit the two possible lifts are
the two endpoints.
-/
noncomputable section
namespace Plane.Sector.Fan
open Filter Topology Set Slit Monodromy Real
open scoped Classical

variable {ι : Type} [Fintype ι] [Nonempty ι] {R : ℝ} (P : Fan ι R)
  {X : ℂ → ℂ} {z : ℂ} {r t : ℝ}

private theorem arc_closure (A : P.Cut) (hr : r ∈ Ioo 0 R) (ht : t ∈ Icc (-π) π)
    (hl : ∀ i ∈ A.val, P.angle i r ≤ t) (hu : ∀ i ∉ A.val, t ≤ P.angle i r) :
    pt (turn (P.base r) t) r ∈ closure (P.region A) := by
  have hv := P.unit r hr.1.le
  let p (s : ℝ) := pt (turn (P.base r) s) r
  have hp : Continuous p := by unfold p turn pt; fun_prop
  obtain ⟨h₁,h₂,h₃⟩ := P.bounds A r hr
  have hi : MapsTo p (Ioo (P.low A r) (P.high A r)) (P.region A) := by
    intro s hs
    have hb : s ∈ Ioo (-π) π := ⟨h₁.trans_lt hs.1,hs.2.trans_le h₃⟩
    change ‖p s‖ ∈ Ioo 0 R ∧ P.arg (p s) ∈ Ioo (P.low A ‖p s‖) (P.high A ‖p s‖)
    unfold p arg
    rw [norm_pt (norm_turn hv s) hr.1.le,phase_pt _ _ hr.1,phase_turn hv hb]
    exact ⟨hr,hs⟩
  apply hi.closure hp
  rw [closure_Ioo h₂.ne]
  constructor
  · rw [low,Finset.sup'_le_iff]
    intro i _
    split
    · exact hl i ‹_›
    · exact ht.1
  rw [high,Finset.le_inf'_iff]
  intro i _
  split
  · exact ht.2
  · exact hu i ‹_›

private theorem closure_arc (A : P.Cut) (hr : ‖z‖ ∈ Ioo 0 R)
    (hz : z ∈ closure (P.region A)) :
    ∃ t ∈ Icc (-π) π, z = pt (turn (P.base ‖z‖) t) ‖z‖ ∧
      (∀ i ∈ A.val, P.angle i ‖z‖ ≤ t) ∧ (∀ i ∉ A.val, t ≤ P.angle i ‖z‖) := by
  have hne := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hb : ∀ᶠ x in 𝓝[P.region A] z, P.arg x ∈ Icc (-π) π := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Ioo_subset_Icc_self ((P.mem_region A x).mp hx).2.1
  obtain ⟨t,ht,hu⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently hb.frequently
  obtain ⟨u,ht',hu'⟩ := hu.exists_seq_tendsto
  have hseq := (tendsto_nhdsWithin_iff.mp hu').1
  have hreg := (tendsto_nhdsWithin_iff.mp hu').2
  have hn := hseq.norm
  have hθ : Tendsto (fun n => ((P.arg (u n)):ℂ)) atTop (𝓝 (t:ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ht'
  have hc : Tendsto (fun n => P.base ‖u n‖) atTop (𝓝 (P.base ‖z‖)) :=
    (P.curve.continuousAt (Ici_mem_nhds hr.1)).tendsto.comp hn
  have harg (i : ι) : Tendsto (fun n => P.angle i ‖u n‖) atTop (𝓝 (P.angle i ‖z‖)) :=
    ((P.angle_cont i).continuousAt (isOpen_Ioo.mem_nhds hr)).tendsto.comp hn
  refine ⟨t,ht,?_,?_,?_⟩
  · have hp : Tendsto (fun n => pt (turn (P.base ‖u n‖) (P.arg (u n))) ‖u n‖) atTop
        (𝓝 (pt (turn (P.base ‖z‖) t) ‖z‖)) :=
      ((Complex.continuous_ofReal.tendsto _).comp hn).mul
        (((hθ.mul_const Complex.I).cexp).mul hc.neg)
    exact tendsto_nhds_unique hseq (hp.congr (fun n => recover_turn (P.unit _ (norm_nonneg _)) _))
  · intro i hi
    exact le_of_tendsto_of_tendsto (harg i) ht'
      (hreg.mono fun n h => ((((P.mem_region A _).mp h).2.2 i).1 hi).le)
  intro i hi
  exact le_of_tendsto_of_tendsto ht' (harg i)
    (hreg.mono fun n h => ((((P.mem_region A _).mp h).2.2 i).2 hi).le)

private theorem turn_left (v : ℂ) : turn v (-π) = v := by
  simp [turn,Complex.exp_neg_pi_mul_I]

private theorem turn_right (v : ℂ) : turn v π = v := by
  simp [turn,Complex.exp_pi_mul_I]

theorem frontier_zero (hf : P.Equilibria X) (A : P.Cut) (hr : ‖z‖ ∈ Ioo 0 R)
    (hz : z ∈ frontier (P.region A)) : X z = 0 := by
  rw [(P.region_open A).frontier_eq] at hz
  by_contra h
  obtain ⟨B,hB⟩ := (P.moving hf z).mpr ⟨hr,h⟩
  have hn : A ≠ B := fun he => hz.2 (he.symm ▸ hB)
  exact Set.disjoint_left.mp ((P.disjoint hn).closure_left (P.region_open B)) hz.1 hB

private theorem at_zero (hf : P.Equilibria X) (hz : X z = 0) (A : P.Cut) :
    z ∈ frontier (P.region A) ↔ z ∈ closure (P.region A) := by
  rw [(P.region_open A).frontier_eq]
  exact ⟨fun h => h.1,fun h => ⟨h,fun hm => ((P.moving hf z).mp ⟨A,hm⟩).2 hz⟩⟩


private theorem slit_incident (hr : ‖z‖ ∈ Ioo 0 R) (hh : On (P.base ‖z‖) z) :
    ∃ A B : P.Cut, A ≠ B ∧ ∀ D : P.Cut, z ∈ closure (P.region D) ↔ D = A ∨ D = B := by
  let A : P.Cut := ⟨∅,fun _ hi => (notMem_empty _ hi).elim⟩
  let B : P.Cut := ⟨univ,fun _ _ j hj => (hj (mem_univ j)).elim⟩
  have hne : A ≠ B := by
    intro he
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi : i ∈ A.val := he.symm ▸ (show i ∈ B.val from mem_univ _)
    exact notMem_empty i hi
  have hu := P.unit _ hr.1.le
  have harg := phase_on hu hh
  have he := recover_turn hu z
  rw [harg,turn_right] at he
  refine ⟨A,B,hne,fun D => ?_⟩
  constructor
  · intro hz
    obtain ⟨t,ht,heq,hl,hh'⟩ := P.closure_arc D hr hz
    rcases ht.1.eq_or_lt with h|hl'
    · left
      apply Subtype.ext
      exact eq_empty_of_forall_notMem fun i hi =>
        (P.angle_mem i hr).1.not_ge ((hl i hi).trans_eq h.symm)
    rcases ht.2.eq_or_lt with h|hu'
    · right
      apply Subtype.ext
      exact eq_univ_of_forall fun i => by_contra fun hi =>
        (P.angle_mem i hr).2.not_ge (h.symm.trans_le (hh' i hi))
    have hq := congrArg (phase (P.base ‖z‖)) heq
    rw [harg,phase_pt _ _ hr.1,phase_turn hu ⟨hl',hu'⟩] at hq
    exact (hu'.ne hq.symm).elim
  rintro (rfl|rfl)
  · have hm := P.arc_closure A hr (left_mem_Icc.mpr (neg_lt_self pi_pos).le)
      (fun i hi => (notMem_empty i hi).elim) (fun i _ => (P.angle_mem i hr).1.le)
    rwa [turn_left,he] at hm
  · have hm := P.arc_closure B hr (right_mem_Icc.mpr (neg_lt_self pi_pos).le)
      (fun i _ => (P.angle_mem i hr).2.le) (fun i hi => (hi (mem_univ i)).elim)
    rwa [turn_right,he] at hm

private theorem arm_incident (hr : ‖z‖ ∈ Ioo 0 R) (k : ι) (hh : On (P.arm k ‖z‖) z) :
    ∃ A B : P.Cut, A ≠ B ∧ ∀ D : P.Cut, z ∈ closure (P.region D) ↔ D = A ∨ D = B := by
  let A : P.Cut := ⟨{i | P.angle i ‖z‖ < P.angle k ‖z‖},
    fun i hi j hj _ hs => P.ordered hr (lt_of_lt_of_le hi (not_lt.mp hj)) hs⟩
  let B : P.Cut := ⟨{i | P.angle i ‖z‖ ≤ P.angle k ‖z‖},
    fun i hi j hj _ hs => P.ordered hr (lt_of_le_of_lt hi (not_le.mp hj)) hs⟩
  have hne : A ≠ B := by
    intro he
    have hk : k ∈ A.val := he.symm ▸ (show k ∈ B.val from le_refl (P.angle k ‖z‖))
    exact lt_irrefl (P.angle k ‖z‖) hk
  have hu := P.unit _ hr.1.le
  have harg : phase (P.base ‖z‖) z = P.angle k ‖z‖ :=
    (phase_eq_on hu (P.units k _ hr) (norm_pos_iff.mp hr.1)).mpr hh
  have he := recover_turn hu z
  rw [harg] at he
  have hno : ¬ On (P.base ‖z‖) z :=
    fun h => (P.angle_mem k hr).2.ne (harg.symm.trans (phase_on hu h))
  refine ⟨A,B,hne,fun D => ?_⟩
  constructor
  · intro hz
    obtain ⟨t,ht,heq,hl,hh'⟩ := P.closure_arc D hr hz
    have hl' := ht.1.lt_of_ne fun h => hno ⟨_,hr.1,by rwa [← h,turn_left] at heq⟩
    have hu' := ht.2.lt_of_ne fun h => hno ⟨_,hr.1,by rwa [h,turn_right] at heq⟩
    have hq := congrArg (phase (P.base ‖z‖)) heq
    rw [harg,phase_pt _ _ hr.1,phase_turn hu ⟨hl',hu'⟩] at hq
    subst t
    by_cases hk : k ∈ D.val
    · right
      apply Subtype.ext
      ext i
      change i ∈ D.val ↔ P.angle i ‖z‖ ≤ P.angle k ‖z‖
      refine ⟨hl i,fun hi => ?_⟩
      rcases hi.eq_or_lt with h|h
      · rwa [P.angle_inj hr h]
      exact by_contra fun hn => h.not_ge (hh' i hn)
    left
    apply Subtype.ext
    ext i
    change i ∈ D.val ↔ P.angle i ‖z‖ < P.angle k ‖z‖
    refine ⟨fun hi => (hl i hi).lt_of_ne (fun h => hk (P.angle_inj hr h ▸ hi)),
      fun hi => by_contra fun hn => hi.not_ge (hh' i hn)⟩
  rintro (rfl|rfl)
  · have hm := P.arc_closure A hr (Ioo_subset_Icc_self (P.angle_mem k hr))
      (fun i hi => le_of_lt hi) (fun i hi => not_lt.mp hi)
    rwa [he] at hm
  · have hm := P.arc_closure B hr (Ioo_subset_Icc_self (P.angle_mem k hr))
      (fun i hi => hi) (fun i hi => (not_le.mp hi).le)
    rwa [he] at hm

/-- Every nonzero equilibrium inside the disk belongs to the frontiers
of exactly two adjacent regions. -/
theorem incident (hf : P.Equilibria X) (hr : ‖z‖ ∈ Ioo 0 R) (hz : X z = 0) :
    ∃ A B : P.Cut, A ≠ B ∧ ∀ D : P.Cut, z ∈ frontier (P.region D) ↔ D = A ∨ D = B := by
  simp_rw [P.at_zero hf hz]
  rcases (hf z hr).mp hz with h|⟨i,h⟩
  · exact P.slit_incident hr h
  · exact P.arm_incident hr i h

theorem two_frontiers (hf : P.Equilibria X) (hn : z ≠ 0) (hr : ‖z‖ < R) (hz : X z = 0) :
    ∃ A B : P.Cut, A ≠ B ∧ z ∈ frontier (P.region A) ∩ frontier (P.region B) := by
  obtain ⟨A,B,hne,h⟩ := P.incident hf ⟨norm_pos_iff.mpr hn,hr⟩ hz
  exact ⟨A,B,hne,(h _).mpr (.inl rfl),(h _).mpr (.inr rfl)⟩


/-- Around a nonzero boundary point the stationary set coincides with
the boundary of either incident region. -/
theorem frontier_local (hf : P.Equilibria X) (D : P.Cut) (hn : z ≠ 0)
    (hr : ‖z‖ < R) (hz : z ∈ frontier (P.region D)) :
    ∀ᶠ y in 𝓝 z, X y = 0 ↔ y ∈ frontier (P.region D) := by
  have hI : ‖z‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hn,hr⟩
  obtain ⟨A,B,_,h⟩ := P.incident hf hI (P.frontier_zero hf D hI hz)
  have hh : ∀ᶠ y in 𝓝 z, ∀ C : P.Cut, y ∈ frontier (P.region C) → C = A ∨ C = B := by
    apply eventually_all.mpr
    intro C
    by_cases hc : z ∈ frontier (P.region C)
    · exact Eventually.of_forall fun _ _ => (h C).mp hc
    filter_upwards [isClosed_frontier.isOpen_compl.mem_nhds hc] with y hy he
    exact (hy he).elim
  filter_upwards [continuous_norm.continuousAt.eventually (isOpen_Ioo.mem_nhds hI),hh]
    with y hy hh'
  refine ⟨fun he => ?_,P.frontier_zero hf D hy⟩
  obtain ⟨U,V,hUV,hu,hv⟩ := P.two_frontiers hf (norm_pos_iff.mp hy.1) hy.2 he
  have hu' := hh' U hu
  have hv' := hh' V hv
  have hd := (h D).mp hz
  have hs : D = U ∨ D = V := by grind
  exact hs.elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv)

end Plane.Sector.Fan
