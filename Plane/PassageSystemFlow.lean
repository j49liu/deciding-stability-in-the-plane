import Plane.PassageSystem

/-!
# Small periodic orbits and isolated passage solutions

Each small periodic orbit hits the section. On the orbit, all iterates of
the return stay in the section interval. A fixed point gives a closed
trajectory. Continuity of its return time at positive radius keeps the
nearby closed trajectories in any given open neighborhood of the orbit.
-/

namespace Plane.Return
open Set Filter Topology Predictor
variable {E : Type*} [NormedAddCommGroup E] {f : Evolution E}
    {P : ℝ → ℝ} {a r : ℝ}

private theorem complete {x : E} (hp : f.Returns x) (t : ℝ) (ht : 0 ≤ t) : f.live x t := by
  obtain ⟨T,hT,h⟩ := hp.repeat
  obtain ⟨n,hn⟩ := exists_nat_gt (t/T)
  exact Evolution.live_mono (h n).1 ⟨ht,((div_lt_iff₀ hT).mp hn).le⟩

namespace Section
variable (s : Section f P a)

private theorem orbit_in_turn (hr : r ∈ Fixed P a) :
    orbit f (s.ray r) ⊆ f.run (s.ray r) '' Icc 0 (s.time r) := by
  rintro _ ⟨t,ht,hl,rfl⟩
  have hi (j : ℕ) : P^[j] r ∈ Ioo 0 a := by rw [Function.iterate_fixed hr.2]; exact hr.1
  have hex : ∃ n, t < s.elapsed r n :=
    ((s.unbounded_time hi).eventually (eventually_gt_atTop t)).exists
  obtain ⟨n,hn,hprev⟩ : ∃ n, t < s.elapsed r n ∧ ∀ j < n, ¬t < s.elapsed r j :=
    ⟨Nat.find hex,Nat.find_spec hex,fun _ hj => Nat.find_min hex hj⟩
  cases n with
  | zero => exact (not_lt.mpr ht hn).elim
  | succ n =>
    rw [elapsed,Function.iterate_fixed hr.2] at hn
    have hd := le_of_not_gt (hprev n (by omega))
    obtain ⟨hs,_,he⟩ := s.repeated_hit n (fun j _ => hi j)
    have hl' : f.live (s.ray r) (s.elapsed r n + (t - s.elapsed r n)) := by simpa using hl
    have hu := f.evolve _ _ _ hs (sub_nonneg.mpr hd) hl'
    rw [add_sub_cancel,he,Function.iterate_fixed hr.2] at hu
    exact ⟨_,⟨sub_nonneg.mpr hd,by linarith⟩,hu.symm⟩

theorem isolated_of_limit_cycle (hfirst : s.First) (hc : ContinuousOn s.ray (Ici 0))
    (ht : ContinuousOn s.time (Ioo 0 a)) (hr : r ∈ Fixed P a)
    (hC : orbit f (s.ray r) ∈ LimitCycles f) :
    ∀ᶠ u in 𝓝[≠] r, P u ≠ u := by
  obtain ⟨_,V,hV,hsub,honly⟩ := hC
  let W := {p : E × ℝ | f.live p.1 p.2 ∧ f.run p.1 p.2 ∈ V}
  have ho : IsOpen W := f.continuous.isOpen_inter_preimage f.domain hV
  have hw : ({s.ray r} : Set E) ×ˢ Icc 0 (s.time r + 1) ⊆ W := by
    rintro ⟨y,t⟩ ⟨hy,h⟩
    change y = s.ray r at hy
    subst y
    have hl := complete (s.periodic_of_fixed hr) t h.1
    exact ⟨hl,hsub ⟨_,h.1,hl,rfl⟩⟩
  obtain ⟨U,B,hU,_,hu,hb,hUB⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hw
  have hnear : ∀ᶠ y in 𝓝 r, y ∈ Ioo 0 a ∧ s.ray y ∈ U ∧ s.time y < s.time r + 1 :=
    (isOpen_Ioo.eventually_mem hr.1).and
      (((hc.continuousAt (Ici_mem_nhds hr.1.1)).tendsto.eventually
        (hU.eventually_mem (hu (mem_singleton _)))).and
        ((ht.continuousAt (isOpen_Ioo.mem_nhds hr.1)).tendsto.eventually
          (gt_mem_nhds (lt_add_one _))))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hnear] with y hy h hfix
  obtain ⟨hy',hyU,hyT⟩ := h
  have hfix' : y ∈ Fixed P a := ⟨hy',hfix⟩
  have hy0 : s.ray y ≠ 0 := norm_pos_iff.mp (by rw [s.norm_ray y hy'.1]; exact hy'.1)
  apply hy
  apply s.cycle_injective hfirst hfix' hr
  apply honly _ ⟨_,hy0,s.periodic_of_fixed hfix',rfl⟩
  intro z hz
  obtain ⟨t,ht',rfl⟩ := s.orbit_in_turn hfix' hz
  exact (hUB (show (s.ray y,t) ∈ U ×ˢ B from ⟨hyU,hb ⟨ht'.1,ht'.2.trans hyT.le⟩⟩)).2

theorem small_cycles (hfirst : s.First) (hc : ContinuousOn s.ray (Ici 0))
    (ht : ContinuousOn s.time (Ioo 0 a))
    (h : Near (fun r => P r = r → ¬ (∀ᶠ u in 𝓝[≠] r, P u ≠ u))) :
    NoSmallIsolated f := by
  obtain ⟨b,hb,hh⟩ := h
  obtain ⟨δ,hδ,hd⟩ := s.first b hb
  refine ⟨min δ a,lt_min hδ s.germ.radius,?_⟩
  rintro C hC hsmall
  obtain ⟨x,hx,hp,rfl⟩ := hC.1
  have hbound (y) (hy : y ∈ orbit f x) : ‖y‖ < δ ∧ ‖y‖ < a := by
    have he := hsmall hy
    rwa [Metric.mem_ball,dist_zero_right,lt_min_iff] at he
  obtain ⟨t,ht',hl,r,hr,he⟩ := hd x (norm_pos_iff.mpr hx) (hbound _ (orbit_self _ _)).1
  obtain ⟨hp',ho⟩ := orbit_periodic hp (show s.ray r ∈ orbit f x from
    ⟨t,ht',(hl _ (right_mem_Icc.mpr ht')).1,he⟩)
  have hi : ∀ j, P^[j] r ∈ Ioo 0 a := by
    apply s.ls_tube le_rfl hr.1
    intro u hu
    have hu' := complete hp' u hu
    exact ⟨hu',(hbound _ (by rw [← ho]; exact ⟨u,hu,hu',rfl⟩)).2⟩
  have hf := s.fixed_of_periodic hfirst hr.1 hp' hi
  exact hh r hr hf (s.isolated_of_limit_cycle hfirst hc ht ⟨hi 0,hf⟩ (by rwa [ho]))

end Section

theorem PassageSystem.noSmall {n : ℕ} (S : PassageSystem n) (s : Section f P a)
    (hfirst : s.First) (hc : ContinuousOn s.ray (Ici 0)) (ht : ContinuousOn s.time (Ioo 0 a))
    (h : S.Realizes P) (hf : S.isolated.Finite) : NoSmallIsolated f :=
  s.small_cycles hfirst hc ht (S.no_isolated_roots h hf)

theorem PassageSystem.nonaccumulation {n : ℕ} (S : PassageSystem n)
    (s : AnalyticSection f P a) (ht : ContinuousOn s.time (Ioo 0 a))
    (h : S.Realizes P) (hf : S.isolated.Finite) : NoSmallIsolated f :=
  S.noSmall s.toSection s.no_earlier s.ray_cont ht h hf

end Plane.Return
