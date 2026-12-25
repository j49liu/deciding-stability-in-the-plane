import Plane.ReturnCases
import Plane.FlowPeriodic

/-!
# First returns, limit cycles and the revision bound

A return interval alone need not be a first-return interval. We separate
the first-hit condition and a local flow-box property so that they are
available precisely where fixed points are counted as isolated orbits.
-/

namespace Plane.Return
open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] {f : Evolution E}

def orbit (f : Evolution E) (x : E) : Set E :=
  {y | ∃ t, 0 ≤ t ∧ f.live x t ∧ f.run x t = y}

def Periodic (f : Evolution E) (C : Set E) : Prop :=
  ∃ x, x ≠ 0 ∧ f.Returns x ∧ C = orbit f x

def LimitCycles (f : Evolution E) : Set (Set E) :=
  {C | Periodic f C ∧ ∃ V, IsOpen V ∧ C ⊆ V ∧ ∀ D, Periodic f D → D ⊆ V → D = C}

lemma orbit_self (f : Evolution E) (x : E) : x ∈ orbit f x :=
  ⟨0,le_rfl,f.initial x,f.start x⟩

lemma orbit_trans {x y z : E} (h : y ∈ orbit f x) (h' : z ∈ orbit f y) : z ∈ orbit f x := by
  obtain ⟨s,hs,hl,rfl⟩ := h
  obtain ⟨t,ht,hl',rfl⟩ := h'
  have hlt := (f.existence x s t hs ht).mpr ⟨hl,hl'⟩
  exact ⟨s+t,add_nonneg hs ht,hlt,f.evolve x s t hs ht hlt⟩

lemma orbit_periodic {x y : E} (h : f.Returns x) (hy : y ∈ orbit f x) :
    f.Returns y ∧ orbit f y = orbit f x := by
  obtain ⟨s,hs,hl,rfl⟩ := hy
  obtain ⟨T,hT,h⟩ := h.repeat
  obtain ⟨n,hn⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const hT).eventually
    (eventually_gt_atTop s)).exists
  let t := (n : ℝ)*T - s
  have ht : 0 < t := sub_pos.mpr hn
  have hst : s+t = (n : ℝ)*T := by simp [t]
  have hlt := (h n).1
  have he := (h n).2
  rw [← hst] at hlt he
  rw [f.evolve _ _ _ hs ht.le hlt] at he
  have ht' := ((f.existence x s t hs ht.le).mp hlt).2
  have hts := (f.existence (f.run x s) t s ht.le hs).mpr ⟨ht',by rwa [he]⟩
  refine ⟨⟨t+s,add_pos_of_pos_of_nonneg ht hs,hts,by
    rw [f.evolve _ _ _ ht.le hs hts,he]⟩,Subset.antisymm ?_ ?_⟩
  · exact fun _ hz => orbit_trans ⟨s,hs,hl,rfl⟩ hz
  · exact fun _ hz => orbit_trans ⟨t,ht.le,ht',he⟩ hz

namespace Section
variable {P : ℝ → ℝ} {a r s : ℝ} (S : Section f P a)

def First : Prop := ∀ r ∈ Ioo 0 a, ∀ t ∈ Ioo 0 (S.time r), ∀ s > 0,
  f.run (S.ray r) t ≠ S.ray s

/-- A tubular neighborhood of a regular closed trajectory can be chosen
so that every point hits the prescribed short transverse segment and
all intersections of the neighborhood with the ray lie on that segment. -/
def Tubes : Prop :=
  ∀ r ∈ Fixed P a, ∀ U ∈ 𝓝 r, ∃ V : Set E, IsOpen V ∧ orbit f (S.ray r) ⊆ V ∧
    (∀ y ∈ V, ∃ s ∈ U, S.ray s ∈ orbit f y) ∧
    (∀ s > 0, S.ray s ∈ V → s ∈ U)

theorem periodic_of_fixed (h : r ∈ Fixed P a) : f.Returns (S.ray r) :=
  ⟨_,S.time_pos h.1,(S.hit _ h.1).1,by rw [(S.hit _ h.1).2,h.2]⟩

theorem ray_hit (hfirst : S.First) (hi : ∀ n, P^[n] r ∈ Ioo 0 a)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) (hl : f.live (S.ray r) t)
    (he : f.run (S.ray r) t = S.ray s) : ∃ n : ℕ, 0 < n ∧ P^[n] r = s := by
  have hex : ∃ n, t < S.elapsed r n :=
    ((S.unbounded_time hi).eventually (eventually_gt_atTop t)).exists
  obtain ⟨n,hn,hprev⟩ : ∃ n, t < S.elapsed r n ∧ ∀ j < n, ¬t < S.elapsed r j :=
    ⟨Nat.find hex,Nat.find_spec hex,fun _ hj => Nat.find_min hex hj⟩
  cases n with
  | zero => exact (not_lt.mpr ht.le hn).elim
  | succ n =>
    rw [elapsed] at hn
    have hd := le_of_not_gt (hprev n (by omega))
    rcases hd.eq_or_lt with h|h
    · rw [← h] at he ht
      have hpos : 0 < n := Nat.pos_of_ne_zero fun h0 => by simp [h0,elapsed] at ht
      refine ⟨n,hpos,?_⟩
      rw [← S.norm_repeated_hit n hi,he,S.norm_ray s hs]
    · obtain ⟨hs',_,he'⟩ := S.repeated_hit n (fun j _ => hi j)
      have hu := sub_pos.mpr h
      have hl' : f.live (S.ray r) (S.elapsed r n + (t-S.elapsed r n)) := by simpa using hl
      have hh := f.evolve _ _ _ hs' hu.le hl'
      rw [add_sub_cancel,he,he'] at hh
      exact (hfirst _ (hi n) _ ⟨hu,by linarith⟩ s hs hh.symm).elim

theorem cycle_injective (hfirst : S.First) :
    InjOn (fun r => orbit f (S.ray r)) (Fixed P a) := by
  intro r hr s hs he
  change orbit f (S.ray r) = orbit f (S.ray s) at he
  have hm : S.ray s ∈ orbit f (S.ray r) := he.symm ▸ orbit_self _ _
  obtain ⟨t,ht,hl,h⟩ := hm
  rcases ht.eq_or_lt with h0|ht'
  · rw [← h0,f.start] at h
    rw [← S.norm_ray r hr.1.1,← S.norm_ray s hs.1.1,h]
  · have hi (n : ℕ) : P^[n] r ∈ Ioo 0 a := by rw [Function.iterate_fixed hr.2]; exact hr.1
    obtain ⟨n,_,he⟩ := S.ray_hit hfirst hi hs.1.1 ht' hl h
    rwa [Function.iterate_fixed hr.2] at he


theorem fixed_of_periodic (hfirst : S.First) (hr : 0 < r) (h : f.Returns (S.ray r))
    (hi : ∀ n, P^[n] r ∈ Ioo 0 a) : P r = r := by
  obtain ⟨t,ht,hl,he⟩ := h
  obtain ⟨n,hn,h⟩ := S.ray_hit hfirst hi hr ht hl he
  rcases lt_trichotomy (P r) r with hlt|hfix|hgt
  · have hm : StrictAnti (fun i : ℕ => P^[i] r) := by
      apply strictAnti_nat_of_succ_lt
      intro i
      induction i with
      | zero => exact hlt
      | succ i ih =>
        simpa only [Function.iterate_succ_apply'] using S.germ.order (hi (i+1)) (hi i) ih
    exact ((hm hn).ne h).elim
  · exact hfix
  · have hm : StrictMono (fun i : ℕ => P^[i] r) := by
      apply strictMono_nat_of_lt_succ
      intro i
      induction i with
      | zero => exact hgt
      | succ i ih =>
        simpa only [Function.iterate_succ_apply'] using S.germ.order (hi i) (hi (i+1)) ih
    exact ((hm hn).ne' h).elim

/-- An isolated positive fixed point of the first return gives a limit
cycle in the ordinary neighborhood sense. -/
theorem limit_cycle (hfirst : S.First) (ht : S.Tubes) (hr : r ∈ Fixed P a)
    (hiso : ∀ᶠ s in 𝓝[≠] r, P s ≠ s) :
    orbit f (S.ray r) ∈ LimitCycles f := by
  have h0 : S.ray r ≠ 0 := norm_pos_iff.mp (by rw [S.norm_ray _ hr.1.1]; exact hr.1.1)
  refine ⟨⟨_,h0,S.periodic_of_fixed hr,rfl⟩,?_⟩
  let U := {s | s ∈ Ioo 0 a ∧ (s ≠ r → P s ≠ s)}
  have hu : U ∈ 𝓝 r := inter_mem (isOpen_Ioo.mem_nhds hr.1) (eventually_nhdsWithin_iff.mp hiso)
  obtain ⟨V,hV,hc,hit,honly⟩ := ht r hr U hu
  refine ⟨V,hV,hc,?_⟩
  rintro _ ⟨x,_,hp,rfl⟩ hD
  obtain ⟨s,hs,hy⟩ := hit x (hD (orbit_self _ _))
  obtain ⟨hp',he⟩ := orbit_periodic hp hy
  have hi (n : ℕ) : P^[n] s ∈ Ioo 0 a := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain ⟨ht',hl,h⟩ := S.repeated_hit n ih
      have hmem : S.ray (P^[n] s) ∈ orbit f x := by rw [← he]; exact ⟨_,ht',hl,h⟩
      have hpos : 0 < P^[n] s := by
        cases n with
        | zero => exact hs.1.1
        | succ n =>
          rw [Function.iterate_succ_apply']
          exact S.germ.positive _ (ih n (by omega))
      exact (honly _ hpos (hD hmem)).1
  have hs' := S.fixed_of_periodic hfirst hs.1.1 hp' hi
  have : s = r := by_contra fun hn => hs.2 hn hs'
  rw [← he,this]

/-- No extension of the analytic return through zero is required.
Finiteness of the ambient limit cycles gives a numerical bound on the
number of section fixed points in the noncenter case. -/
theorem fixed_count (hp : AnalyticOnNhd ℝ P (Ioo 0 a)) (hfirst : S.First) (ht : S.Tubes)
    (hf : (LimitCycles f).Finite) :
    (∀ r ∈ Ioo 0 a, P r = r) ∨
    ((Fixed P a).Finite ∧ (Fixed P a).ncard ≤ (LimitCycles f).ncard) := by
  by_cases hc : ∀ r ∈ Ioo 0 a, P r = r
  · exact .inl hc
  have hm : MapsTo (fun r => orbit f (S.ray r)) (Fixed P a) (LimitCycles f) := by
    intro r hr
    apply S.limit_cycle hfirst ht hr
    rcases (hp r hr.1).eventually_eq_or_eventually_ne analyticAt_id with he|he
    · have hh := hp.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id isPreconnected_Ioo hr.1 he
      exact (hc fun _ hs => hh hs).elim
    · exact he
  exact .inr ⟨Set.Finite.of_injOn hm (S.cycle_injective hfirst) hf,
    ncard_le_ncard_of_injOn _ hm (S.cycle_injective hfirst) hf⟩

end Section
end Plane.Return
