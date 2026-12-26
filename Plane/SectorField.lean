import Plane.SectorOriented

/-!
# A sector-free statement of the instability test

There are two witnesses. One is an outgoing characteristic of the
original field. The other consists entirely of local conditions on the
field and its zero set. The second witness needs neither an auxiliary
factorization nor the labels of the sectors.
-/
noncomputable section
namespace Plane.Sector
open Set Filter Topology Metric AlgebraicSeries

variable {X : ℂ → ℂ} {R r : ℝ} {z : ℂ} {ι : Type} [Fintype ι] [Nonempty ι]
    (D : Reduction X R) (P : Fan ι r)

theorem Fan.incident_outward (hp : P.Equilibria X) (hx : Active X z)
    (hn : z ≠ 0) (hr : ‖z‖ < r) :
    ∃ i, z ∈ frontier (P.region i) ∧ z ∈ closure (P.region i ∩ Outward X) := by
  have h : z ∈ closure (⋃ i, P.region i ∩ Outward X) := by
    apply mem_closure_iff_frequently.mpr
    apply ((mem_closure_iff_frequently.mp hx.2.2).and_eventually
      ((eventually_ne_nhds hn).and ((continuous_norm.tendsto z).eventually
        (gt_mem_nhds hr)))).mono
    rintro y ⟨hy,hy₁,hy₂⟩
    have hne : X y ≠ 0 := fun he => by simp [Outward,he] at hy
    obtain ⟨i,hi⟩ := (P.moving hp y).mpr ⟨⟨norm_pos_iff.mpr hy₁,hy₂⟩,hne⟩
    exact mem_iUnion.mpr ⟨i,hi,hy⟩
  rw [closure_iUnion_of_finite] at h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  refine ⟨i,⟨closure_mono inter_subset_left hi,fun hh => ?_⟩,hi⟩
  exact ((P.moving hp z).mp ⟨i,interior_subset hh⟩).2 hx.1

theorem Reduction.arm_test (hp : P.Equilibria X) (hle : r ≤ R)
    (h : BoundaryDeparture D P) : ArmTest X := by
  obtain ⟨i,b,d,ho,_,x,hx,ht,_,hs,hf⟩ := h
  obtain ⟨M⟩ := Reduction.choice ho hle
  have hn (t : ℝ) (h : 0 ≤ t) := M.reverse.nonzero hx h (M.complete _ _ h)
  have ht' : Tendsto (b.run x) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.2,(eventually_ge_atTop (0:ℝ)).mono fun _ ht => hn _ ht⟩
  have hi := (inward_frequently M.solves M.reverse hx ht).and_eventually
    (eventually_ge_atTop (0:ℝ))
  apply ht'.frequently (p := Active X)
  apply hi.mono
  rintro t ⟨hneg,ht⟩
  have hh := hf t ht
  have he := P.frontier_local hp i (hn t ht) (hs t ht) hh.1
  have hz := he.self_of_nhds.mpr hh.1
  have ht₁ : Tendsto (b.run (b.run x t)) (𝓝 0) (𝓝 (b.run x t)) := by
    simpa only [b.start] using (M.solves _ 0 le_rfl (b.initial _)).continuousAt.tendsto
  have hpres : Preserved X b (b.run x t) := by
    filter_upwards [(hh.2.self_of_nhds hh.1).1,
      (ht₁.eventually he).filter_mono nhdsWithin_le_nhds] with u hu hu' using hu'.mpr hu
  exact M.active ⟨hh.1,hpres.tangent M.solves hz,hneg⟩ (hn _ ht) (hs _ ht) hz

theorem Reduction.of_arm_test (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0)
    (hn : ¬ X =ᶠ[𝓝 0] 0) (hr : 0 < r) (hle : r ≤ R) (hp : P.Equilibria X)
    (h : ArmTest X) : ClosedDeparture D P := by
  obtain ⟨K,hK⟩ := D.regions P hr hle hp
  have hm (i : P.Cut) : Nonempty (Choice X r (P.region i) (K i).b) :=
    Reduction.choice (hK i).2 hle
  let M := fun i => Classical.choice (hm i)
  have hs : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i, z ∈ Sliding X (M i).B (P.region i) → z ≠ 0 →
      (K i).b.Attracted z ∧ ∀ t, 0 ≤ t → (K i).b.run z t ∈ closure (P.region i) := by
    apply eventually_all.mpr
    intro i
    obtain ⟨δ,hδ,he⟩ := P.sliding hp ha hz hn hr (M i).solves (M i).back (M i).analytic
      (M i).ne (M i).complete (M i).reverse i
    filter_upwards [ball_mem_nhds 0 hδ] with z hz' h hne
    exact he z h hne (mem_ball_zero_iff.mp hz')
  have hu := hs.and ((tangent_radial ha hz hn).and (isOpen_ball.eventually_mem
    (mem_ball_self (x := (0:ℂ)) hr)))
  obtain ⟨z,hz',hne,h₁,h₂,h₃⟩ := (h.and_eventually ((show ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 from self_mem_nhdsWithin).and
    (hu.filter_mono nhdsWithin_le_nhds))).exists
  have hb := mem_ball_zero_iff.mp h₃
  obtain ⟨i,hf,hi⟩ := P.incident_outward hp hz' hne hb
  exact ⟨i,_,(hK i).2,z,hne,h₁ i ((M i).sliding hf hne hb hz' hi (h₂ hne hz'.1)) hne⟩

/-- In the presence of accumulating equilibria the ordinary
characteristic test needs just one extra predicate on the zero set. -/
theorem instability_nonzero (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0)
    (hn : ¬ X =ᶠ[𝓝 0] 0) (hi : ¬ Cycle.Isolated X) :
    ¬ ODE.LS X ↔ Characteristic (-X) ∨ ArmTest X := by
  obtain ⟨R,r,D,m,P,hr,hle,hp,_,hc⟩ := sector_lemma ha hz hn hi
  refine ⟨fun h => ((D.original P ha hz hn hr hle hp).mp h).imp_right (D.arm_test P hp hle),
    fun h => h.elim (outgoing_original ha hz) (hc.mpr ∘ D.of_arm_test P ha hz hn hr hle hp)⟩


theorem stable_zero (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (he : X =ᶠ[𝓝 0] 0) :
    ODE.LS X := by
  obtain ⟨M⟩ := model ha hz
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (M.eq.trans he)
  apply M.ls.mp
  intro ε hε
  refine ⟨min ε r,lt_min hε hr,?_⟩
  intro x hx t ht
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  have hx' : M.F x = 0 := h (by simpa using h₂)
  exact ⟨M.complete _ _ ht,by rwa [stationary M.solves M.lip M.complete hx' ht]⟩

theorem ArmTest.nonzero (h : ArmTest X) : ¬ X =ᶠ[𝓝 0] 0 := by
  intro he
  obtain ⟨z,hz,h₁⟩ := (h.and_eventually (he.eventually_nhds.filter_mono
    nhdsWithin_le_nhds)).exists
  obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hz.2.2).and_eventually h₁).exists
  simp [Outward,hy'] at hy

theorem ArmTest.nonisolated (h : ArmTest X) : ¬ Cycle.Isolated X := by
  rintro ⟨r,hr,he⟩
  have hh : ∀ᶠ z in 𝓝[≠] (0:ℂ), X z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr)]
      with y hy hb using he _ hy (mem_ball_zero_iff.mp hb)
  obtain ⟨z,hz,h₁⟩ := (h.and_eventually hh).exists
  exact h₁ hz.1

theorem instability (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hi : ¬ Cycle.Isolated X) :
    ¬ ODE.LS X ↔ Characteristic (-X) ∨ ArmTest X := by
  by_cases he : X =ᶠ[𝓝 0] 0
  · have hs := stable_zero ha hz he
    exact ⟨fun h => (h hs).elim,fun h => h.elim (outgoing_original ha hz)
      (fun h => (h.nonzero he).elim)⟩
  exact instability_nonzero ha hz he hi

theorem stable (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hi : ¬ Cycle.Isolated X) :
    ODE.LS X ↔ ¬ Characteristic (-X) ∧ ¬ ArmTest X := by
  rw [← not_or,← instability ha hz hi,not_not]

end Plane.Sector
