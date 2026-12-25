import Plane.FlowDefs

/-!
# Compact tests for continuous partial flows

All times in the asymptotic-stability tests may be taken to be positive
integers, a subclass of the rational times used in the paper. Nonexistence
at a tested time always falsifies the corresponding inclusion.
-/

open Set Filter Topology Metric

namespace Plane.Evolution

variable {E : Type*} [NormedAddCommGroup E] (f : Evolution E)

theorem ls_iff :
    f.LS ↔ ∀ m : ℕ, ∃ k : ℕ, ¬ f.Violates (1/(k+1)) (1/(m+1)) := by
  constructor
  · intro hs m
    obtain ⟨δ, hδ, h⟩ := hs (1/(m+1)) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, ?_⟩
    rintro ⟨x, hx, t, ht, _, hr⟩
    exact not_lt_of_ge (h x (hx.trans hk) t ht).2.le hr
  · intro ht ε he
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
    obtain ⟨k, hk⟩ := ht m
    refine ⟨1/(k+1), by positivity, ?_⟩
    intro x hx t h
    have bound : ∀ s : ℝ, 0 ≤ s → f.live x s → ‖f.run x s‖ ≤ 1/(m+1) :=
      fun s hs hl => le_of_not_gt (fun hb => hk ⟨x,hx,s,hs,hl,hb⟩)
    have hl := f.continuation x _ bound t h
    exact ⟨hl, (bound _ h hl).trans_lt hm⟩

theorem violates_iff_dense {ι : Type*} {pt : ι → E} (hd : DenseRange pt) (a b : ℝ) :
    f.Violates a b ↔
    ∃ i : ι, ‖pt i‖ < a ∧ ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ f.live (pt i) q ∧ b < ‖f.run (pt i) q‖ := by
  constructor
  · rintro ⟨x, hx, t, ht, hl, hr⟩
    let V : Set (E × ℝ) := {p | ‖p.1‖ < a ∧ f.live p.1 p.2 ∧ b < ‖f.run p.1 p.2‖}
    have ho : IsOpen V :=
      (isOpen_lt continuous_fst.norm continuous_const).inter
        (f.continuous.isOpen_inter_preimage f.domain (isOpen_lt continuous_const continuous_norm))
    obtain ⟨u, hu, v, hv, huv⟩ :=
      mem_nhds_prod_iff.mp (ho.mem_nhds (show (x,t) ∈ V from ⟨hx,hl,hr⟩))
    obtain ⟨i, hi⟩ := hd.exists_mem_open isOpen_interior ⟨x, mem_interior_iff_mem_nhds.mpr hu⟩
    obtain ⟨d, hd, hdv⟩ := Metric.mem_nhds_iff.mp hv
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show t < t+d by linarith)
    have hb : (q : ℝ) ∈ v := hdv <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
      linarith
    have hmem : (pt i, (q : ℝ)) ∈ V := huv ⟨interior_subset hi,hb⟩
    exact ⟨i,hmem.1,q,ht.trans hq.le,hmem.2⟩
  · rintro ⟨i,hx,q,ht,h⟩
    exact ⟨pt i,hx,q,ht,h⟩

theorem small_for_finite_time (S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, ‖x‖ < δ → ∀ t ∈ Icc 0 S,
      f.live x t ∧ ‖f.run x t‖ < ε := by
  let V : Set (E × ℝ) := {p | f.live p.1 p.2 ∧ ‖f.run p.1 p.2‖ < ε}
  have ho : IsOpen V :=
    f.continuous.isOpen_inter_preimage f.domain (isOpen_lt continuous_norm continuous_const)
  have hsub : ({0} : Set E) ×ˢ Icc 0 S ⊆ V := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change x = 0 at hx
    subst x
    exact ⟨f.origin _ ht.1, by simpa [f.fixed t ht.1] using hε⟩
  obtain ⟨u,v,hu,_,hu0,hv,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc ho hsub
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hu0 (mem_singleton 0)))
  exact ⟨δ,hδ,fun x hx t ht => h (show (x,t) ∈ u ×ˢ v from
    ⟨hs (mem_ball_zero_iff.mpr hx),hv ht⟩)⟩

/-- Stable attraction on a compact set is uniform, even without
an existence assumption on points outside the set. -/
theorem uniform_on_compact {K : Set E} (hK : IsCompact K)
    (hs : f.LS) (ha : ∀ x ∈ K, f.Attracted x) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ t : ℝ, N ≤ t → ∀ x ∈ K, f.live x t ∧ ‖f.run x t‖ < ε := by
  obtain ⟨δ,hδ,h⟩ := hs ε he
  let U (n : ℕ) : Set E := {x | f.live x n ∧ ‖f.run x n‖ < δ}
  have ho (n : ℕ) : IsOpen (U n) :=
    (f.continuous.isOpen_inter_preimage f.domain
      (isOpen_lt continuous_norm (continuous_const (y := δ)))).preimage
      (continuous_id.prodMk (continuous_const (y := (n : ℝ))))
  have cover : K ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨T,hT⟩ := Metric.tendsto_atTop.mp (ha x hx).2 δ hδ
    obtain ⟨n,hn⟩ := exists_nat_gt T
    exact mem_iUnion.mpr ⟨n, (ha x hx).1 n (by positivity),
      by simpa [dist_zero_right] using hT _ hn.le⟩
  obtain ⟨s,hsub⟩ := hK.elim_finite_subcover U ho cover
  obtain ⟨N,hN⟩ := s.finite_toSet.bddAbove
  refine ⟨N, ?_⟩
  intro t ht x hx
  obtain ⟨n,hn,hn'⟩ := mem_iUnion₂.mp (hsub hx)
  have hnt : (n : ℝ) ≤ t := le_trans (by exact_mod_cast hN hn : (n : ℝ) ≤ N) ht
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hl := (ha x hx).1 t (hn0.trans hnt)
  refine ⟨hl, ?_⟩
  have hflow := f.evolve x n (t-n) hn0 (sub_nonneg.mpr hnt) (by simpa using hl)
  rw [add_sub_cancel] at hflow
  rw [hflow]
  exact (h _ hn'.2 _ (sub_nonneg.mpr hnt)).2

theorem enters_nat [ProperSpace E] {r ε : ℝ} (hs : f.LS)
    (ha : ∀ x : E, ‖x‖ ≤ r → f.Attracted x) (he : 0 < ε) :
    ∃ n : ℕ, f.Enters r ε (n+1) := by
  obtain ⟨n,hn⟩ := f.uniform_on_compact (isCompact_closedBall 0 r) hs
    (fun x hx => ha x (mem_closedBall_zero_iff.mp hx)) he
  exact ⟨n, fun x hx => hn _ (le_add_of_nonneg_right zero_le_one) x (mem_closedBall_zero_iff.mpr hx)⟩


theorem repeat_entry {r S : ℝ} (hS : 0 ≤ S) (h : f.Enters r r S)
    (n : ℕ) (x : E) (hx : ‖x‖ ≤ r) : f.live x (n*S) ∧ ‖f.run x (n*S)‖ ≤ r := by
  induction n with
  | zero => simpa [f.start] using And.intro (f.initial x) hx
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    have hnext := h _ ih.2
    have hl := (f.existence x (n*S) S (by positivity) hS).mpr ⟨ih.1, hnext.1⟩
    exact ⟨hl, by rw [f.evolve _ _ _ (by positivity) hS hl]; exact hnext.2.le⟩

/-- Repeating a trapping step and then shrinking the image controls every
sufficiently late time, including the times between successive tests. -/
theorem uniform_of_entries {r : ℝ} (hr : 0 < r)
    (h : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ f.Enters r ε T)
    {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → f.Enters r ε t := by
  obtain ⟨S,hS,htrap⟩ := h r hr
  obtain ⟨δ,hδ,hshort⟩ := f.small_for_finite_time S he
  obtain ⟨T,hT,henter⟩ := h δ hδ
  refine ⟨T,hT,?_⟩
  intro t ht x hx
  let n := ⌊(t-T)/S⌋₊
  have hn : (n : ℝ) * S ≤ t - T :=
    (le_div_iff₀ hS).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hS.le))
  have hn' : t - T < ((n : ℝ) + 1)*S :=
    (div_lt_iff₀ hS).mp (Nat.lt_floor_add_one _)
  let s := t - (n*S + T)
  have hs : s ∈ Icc (0 : ℝ) S := by
    dsimp [s]
    constructor <;> linarith
  have step := f.repeat_entry hS.le htrap n x hx
  have enter := henter _ step.2
  have tail := hshort _ enter.2 s hs
  have hTs := (f.existence (f.run x (n*S)) T s hT.le hs.1).mpr ⟨enter.1, tail.1⟩
  have hl := (f.existence x (n*S) (T+s) (by positivity) (add_nonneg hT.le hs.1)).mpr
    ⟨step.1,hTs⟩
  have heq : t = (n : ℝ)*S + (T+s) := by dsimp [s]; ring
  rw [heq]
  refine ⟨hl,?_⟩
  rw [f.evolve _ _ _ (by positivity) (add_nonneg hT.le hs.1) hl,
    f.evolve _ _ _ hT.le hs.1 hTs]
  exact tail.2

theorem stable_attraction_of_entries {r : ℝ} (hr : 0 < r)
    (h : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ f.Enters r ε T) :
    f.LS ∧ ∀ x : E, ‖x‖ ≤ r → f.Attracted x := by
  constructor
  · intro ε he
    obtain ⟨T,_,hT⟩ := f.uniform_of_entries hr h he
    obtain ⟨δ,hδ,hshort⟩ := f.small_for_finite_time T he
    refine ⟨min δ r, lt_min hδ hr, ?_⟩
    intro x hx t ht
    rcases le_total t T with h' | h'
    · exact hshort x (lt_min_iff.mp hx).1 t ⟨ht,h'⟩
    · exact hT t h' x (lt_min_iff.mp hx).2.le
  · intro x hx
    constructor
    · intro s hs
      obtain ⟨T,_,hT⟩ := f.uniform_of_entries hr h hr
      have hl : f.live x (s+T) := (hT (s+T) (le_add_of_nonneg_left hs) x hx).1
      exact ((f.existence x s T hs (by linarith)).mp hl).1
    · refine Metric.tendsto_atTop.mpr ?_
      intro ε he
      obtain ⟨T,_,hT⟩ := f.uniform_of_entries hr h he
      exact ⟨T, fun t ht => by rw [dist_zero_right]; exact (hT t ht x hx).2⟩

theorem attracted_of_entry {x : E} {T : ℝ} (hT : 0 ≤ T) (hl : f.live x T)
    (h : f.Attracted (f.run x T)) : f.Attracted x := by
  constructor
  · intro t ht
    have htot := (f.existence x T t hT ht).mpr ⟨hl,h.1 _ ht⟩
    rw [add_comm] at htot
    exact ((f.existence x t T ht hT).mp htot).1
  · refine Metric.tendsto_atTop.mpr ?_
    intro ε he
    obtain ⟨S,hS⟩ := Metric.tendsto_atTop.mp h.2 ε he
    refine ⟨T + max S 0,?_⟩
    intro t ht
    have hs : max S 0 ≤ t-T := by linarith
    have hn := le_trans (le_max_right S 0) hs
    have hl' := (f.existence x T (t-T) hT hn).mpr ⟨hl,h.1 _ hn⟩
    have eq := f.evolve _ _ _ hT hn hl'
    rw [add_sub_cancel] at eq
    rw [eq]
    exact hS _ ((le_max_left _ _).trans hs)

theorem las_iff [ProperSpace E] :
    f.LAS ↔ ∃ k : ℕ, ∀ m : ℕ, ∃ n : ℕ, f.Enters (1/(k+1)) (1/(m+1)) (n+1) := by
  constructor
  · rintro ⟨hs,δ,hδ,h⟩
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
    exact ⟨k,fun _ => f.enters_nat hs (fun x hx => h x (hx.trans_lt hk)) (by positivity)⟩
  · rintro ⟨k,h⟩
    have hr : (0 : ℝ) < 1/(k+1) := by positivity
    obtain ⟨hs,ha⟩ := f.stable_attraction_of_entries hr (by
      intro ε he
      obtain ⟨m,hm⟩ := exists_nat_one_div_lt he
      obtain ⟨n,hn⟩ := h m
      exact ⟨n+1, by positivity, fun x hx => ⟨(hn x hx).1, (hn x hx).2.trans hm⟩⟩)
    exact ⟨hs,_,hr,fun x hx => ha x hx.le⟩

theorem gas_iff [ProperSpace E] :
    f.GAS ↔ ∀ m : ℕ, ∃ n : ℕ, f.Enters (m+1) (1/(m+1)) (n+1) := by
  constructor
  · rintro ⟨hs,ha⟩ m
    exact f.enters_nat hs (fun x _ => ha x) (by positivity)
  · intro h
    obtain ⟨hs,ha⟩ := f.stable_attraction_of_entries zero_lt_one (by
      intro ε he
      obtain ⟨m,hm⟩ := exists_nat_one_div_lt he
      obtain ⟨n,hn⟩ := h m
      refine ⟨n+1, by positivity, ?_⟩
      intro x hx
      have hle : ‖x‖ ≤ (m : ℝ)+1 := hx.trans (le_add_of_nonneg_left (by positivity))
      exact ⟨(hn x hle).1, (hn x hle).2.trans hm⟩)
    refine ⟨hs,?_⟩
    intro x
    obtain ⟨m,hm⟩ := exists_nat_gt ‖x‖
    obtain ⟨n,hn⟩ := h m
    have hentry := hn x (by linarith)
    apply f.attracted_of_entry (by positivity) hentry.1
    apply ha
    exact hentry.2.le.trans (by rw [div_le_iff₀ (by positivity)]; simp)

end Plane.Evolution
