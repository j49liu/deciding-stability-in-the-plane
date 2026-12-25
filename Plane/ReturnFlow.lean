import Plane.Return
import Plane.FlowDefs

/-!
# Passing between a flow and its return map

The hypotheses concern individual passages to and from a section, not
asymptotic stability. A positive lower bound for the time of a turn
is natural for a locally Lipschitz field near a rest point, since the
angular speed there is bounded. No upper bound is assumed.
-/
namespace Plane.Return

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E]

structure Section (f : Evolution E) (P : ℝ → ℝ) (a : ℝ) where
  germ : Germ P a
  ray : ℝ → E
  norm_ray : ∀ r, 0 < r → ‖ray r‖ = r
  time : ℝ → ℝ
  lower : ∃ c > (0 : ℝ), ∀ r ∈ Ioo 0 a, c ≤ time r
  hit : ∀ r ∈ Ioo 0 a, f.live (ray r) (time r) ∧ f.run (ray r) (time r) = ray (P r)
  arcs : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, ∀ t ∈ Icc 0 (time r),
    f.live (ray r) t ∧ ‖f.run (ray r) t‖ < ε
  first : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : E, 0 < ‖x‖ → ‖x‖ < δ →
    ∃ t : ℝ, 0 ≤ t ∧ (∀ s ∈ Icc 0 t, f.live x s ∧ ‖f.run x s‖ < ε) ∧
      ∃ r ∈ Ioo 0 ε, f.run x t = ray r

namespace Section

variable {f : Evolution E} {P : ℝ → ℝ} {a r : ℝ} (S : Section f P a)

theorem time_pos (hr : r ∈ Ioo 0 a) : 0 < S.time r := by
  obtain ⟨c,hc,h⟩ := S.lower
  exact hc.trans_le (h _ hr)

noncomputable def elapsed (S : Section f P a) (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => elapsed S r n + S.time (P^[n] r)

theorem repeated_hit (n : ℕ) (h : ∀ j < n, P^[j] r ∈ Ioo 0 a) :
    0 ≤ S.elapsed r n ∧ f.live (S.ray r) (S.elapsed r n) ∧
    f.run (S.ray r) (S.elapsed r n) = S.ray (P^[n] r) := by
  induction n with
  | zero => exact ⟨le_rfl, f.initial _,f.start _⟩
  | succ n ih =>
    obtain ⟨ht,hl,hr⟩ := ih fun j hj => h _ (by omega)
    have hi := h n (by omega)
    have ht' := (S.time_pos hi).le
    have hf := S.hit _ hi
    rw [elapsed,Function.iterate_succ_apply']
    have hl' := (f.existence (S.ray r) _ _ ht ht').mpr ⟨hl,by rw [hr]; exact hf.1⟩
    exact ⟨add_nonneg ht ht',hl',by rw [f.evolve _ _ _ ht ht' hl',hr,hf.2]⟩

theorem unbounded_time (h : ∀ j, P^[j] r ∈ Ioo 0 a) :
    Tendsto (S.elapsed r) atTop atTop := by
  obtain ⟨c,hc,hc'⟩ := S.lower
  refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  intro n
  induction n with
  | zero => simp [elapsed]
  | succ n ih =>
    rw [elapsed,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (hc' _ (h n))

/-- Small complete turns cover the entire positive orbit. -/
theorem bounded_orbit {ε δ : ℝ}
    (h : ∀ n, P^[n] r ∈ Ioo 0 a)
    (small : ∀ n, P^[n] r ∈ Ioo 0 δ)
    (arcs : ∀ s ∈ Ioo 0 δ, ∀ t ∈ Icc 0 (S.time s),
      f.live (S.ray s) t ∧ ‖f.run (S.ray s) t‖ < ε)
    (t : ℝ) (ht : 0 ≤ t) :
    f.live (S.ray r) t ∧ ‖f.run (S.ray r) t‖ < ε := by
  have hex : ∃ n, t < S.elapsed r n := ((S.unbounded_time h).eventually (eventually_gt_atTop t)).exists
  obtain ⟨n,hn,hprev⟩ := Nat.find_spec hex |> fun hh =>
    show ∃ n, t < S.elapsed r n ∧ ∀ j < n, ¬t < S.elapsed r j from
      ⟨Nat.find hex, hh, fun _ hj => Nat.find_min hex hj⟩
  cases n with
  | zero => exact (not_lt.mpr ht hn).elim
  | succ n =>
    rw [elapsed] at hn
    have hd := le_of_not_gt (hprev n (by omega))
    obtain ⟨hs,hl,hr⟩ := S.repeated_hit n (fun j _ => h j)
    obtain ⟨hx,hy⟩ := arcs _ (small n) (t-S.elapsed r n) ⟨sub_nonneg.mpr hd,by linarith⟩
    have he := (f.existence (S.ray r) _ _ hs (sub_nonneg.mpr hd)).mpr ⟨hl,by rw [hr]; exact hx⟩
    have hb := f.evolve _ _ _ hs (sub_nonneg.mpr hd) he
    rw [hr, add_sub_cancel] at hb
    rw [add_sub_cancel] at he
    exact ⟨he,by rw [hb]; exact hy⟩

theorem norm_repeated_hit (n : ℕ) (h : ∀ j, P^[j] r ∈ Ioo 0 a) :
    ‖f.run (S.ray r) (S.elapsed r n)‖ = P^[n] r := by
  rw [(S.repeated_hit n (fun j _ => h j)).2.2, S.norm_ray _ (h n).1]

theorem ls_tube {ε : ℝ} (he : ε ≤ a) (hr : 0 < r)
    (h : ∀ t : ℝ, 0 ≤ t → f.live (S.ray r) t ∧ ‖f.run (S.ray r) t‖ < ε) :
    ∀ n, P^[n] r ∈ Ioo 0 ε := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hi (j : ℕ) (hj : j < n) : P^[j] r ∈ Ioo 0 a :=
      ⟨(ih j hj).1,(ih j hj).2.trans_le he⟩
    obtain ⟨ht,_,hx⟩ := S.repeated_hit n hi
    have hp : 0 < P^[n] r := by
      cases n with
      | zero => exact hr
      | succ n =>
        rw [Function.iterate_succ_apply']
        exact S.germ.positive _ (hi n (by omega))
    exact ⟨hp,by simpa only [hx,S.norm_ray _ hp] using (h _ ht).2⟩

include S

theorem ls_iff : f.LS ↔ LS P := by
  constructor
  · intro hs ε he
    obtain ⟨δ,hd,h⟩ := hs _ (lt_min he S.germ.radius)
    refine ⟨δ,hd,fun r hr n => ?_⟩
    have hx := S.ls_tube (min_le_right ε a) hr.1
      (h (S.ray r) (by rw [S.norm_ray _ hr.1]; exact hr.2)) n
    exact ⟨hx.1,(lt_min_iff.mp hx.2).1⟩
  · intro hs ε he
    obtain ⟨δ,hd,harcs⟩ := S.arcs ε he
    obtain ⟨b,hb,hb'⟩ := hs _ (lt_min S.germ.radius hd)
    obtain ⟨c,hc,hc'⟩ := S.first _ (lt_min hb he)
    refine ⟨c,hc,fun x hx t ht => ?_⟩
    rcases eq_or_ne x 0 with rfl|hne
    · exact ⟨f.origin _ ht, by rw [f.fixed _ ht,norm_zero]; exact he⟩
    obtain ⟨s,hs,ha,r,hr,hx'⟩ := hc' x (norm_pos_iff.mpr hne) hx
    by_cases hts : t ≤ s
    · exact ⟨(ha t ⟨ht,hts⟩).1,(lt_min_iff.mp (ha t ⟨ht,hts⟩).2).2⟩
    have hu := sub_nonneg.mpr (le_of_not_ge hts)
    have hi := hb' r ⟨hr.1,(lt_min_iff.mp hr.2).1⟩
    obtain ⟨hl,hz⟩ := S.bounded_orbit (r := r)
      (fun n => ⟨(hi n).1,(lt_min_iff.mp (hi n).2).1⟩)
      (fun n => ⟨(hi n).1,(lt_min_iff.mp (hi n).2).2⟩) harcs (t-s) hu
    have hls := (ha s ⟨hs, le_rfl⟩).1
    have hp := (f.existence x _ _ hs hu).mpr ⟨hls,by rw [hx']; exact hl⟩
    have hy := f.evolve _ _ _ hs hu hp
    rw [add_sub_cancel,hx'] at hy
    rw [add_sub_cancel] at hp
    exact ⟨hp,by rw [hy]; exact hz⟩

omit S in
theorem attraction_of_visits {x : E} (hs : f.LS)
    (hvis : ∀ δ : ℝ, 0 < δ → ∃ s : ℝ, 0 ≤ s ∧ f.live x s ∧ ‖f.run x s‖ < δ) :
    f.Attracted x := by
  have h (ε : ℝ) (he : 0 < ε) :
      ∃ s, 0 ≤ s ∧ f.live x s ∧ ∀ t, s ≤ t → f.live x t ∧ ‖f.run x t‖ < ε := by
    obtain ⟨δ,hd,h⟩ := hs ε he
    obtain ⟨s,hs',hl,hd'⟩ := hvis δ hd
    refine ⟨s,hs',hl,fun t ht => ?_⟩
    obtain ⟨hl',hx⟩ := h (f.run x s) hd' (t-s) (sub_nonneg.mpr ht)
    have hp := (f.existence x _ _ hs' (sub_nonneg.mpr ht)).mpr ⟨hl,hl'⟩
    have hy := f.evolve _ _ _ hs' (sub_nonneg.mpr ht) hp
    rw [add_sub_cancel] at hp hy
    exact ⟨hp,by rw [hy]; exact hx⟩
  constructor
  · obtain ⟨s,_,hl,h⟩ := h 1 one_pos
    intro t ht
    rcases le_total t s with hts | hts
    · exact ((f.existence x _ _ ht (sub_nonneg.mpr hts)).mp (by rw [add_sub_cancel]; exact hl)).1
    · exact (h t hts).1
  · rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨s,_,_,h⟩ := h ε he
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [dist_zero_right]
    exact (h t ht).2

theorem las_iff : f.LAS ↔ LAS P := by
  constructor
  · rintro ⟨hs,δ,hδ,hc⟩
    obtain ⟨b,hb,h⟩ := S.ls_iff.mp hs a S.germ.radius
    refine ⟨S.ls_iff.mp hs,min δ b,lt_min hδ hb,fun r hr => ?_⟩
    have hi := h r ⟨hr.1,(lt_min_iff.mp hr.2).2⟩
    have ht := (hc (S.ray r) (by rw [S.norm_ray _ hr.1]; exact (lt_min_iff.mp hr.2).1)).2
    have ht' := (ht.comp (S.unbounded_time hi)).norm
    simpa only [Function.comp_def,S.norm_repeated_hit _ hi,norm_zero] using ht'
  · rintro ⟨hs,δ,hδ,hc⟩
    have hls := S.ls_iff.mpr hs
    obtain ⟨b,hb,h⟩ := hs a S.germ.radius
    obtain ⟨c,hc',hfirst⟩ := S.first _ (lt_min hδ hb)
    refine ⟨hls,c,hc',fun x hx => attraction_of_visits hls (fun η hη => ?_)⟩
    rcases eq_or_ne x 0 with rfl | hne
    · exact ⟨0,le_rfl,f.initial _,by rw [f.start,norm_zero]; exact hη⟩
    obtain ⟨s,hs',ha,r,hr,hx'⟩ := hfirst x (norm_pos_iff.mpr hne) hx
    have hi := h r ⟨hr.1,(lt_min_iff.mp hr.2).2⟩
    have ht := hc r ⟨hr.1,(lt_min_iff.mp hr.2).1⟩
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hη)).exists
    obtain ⟨ht',hl,_⟩ := S.repeated_hit n (fun j _ => hi j)
    have hls' := (ha s ⟨hs',le_rfl⟩).1
    have hp := (f.existence x _ _ hs' ht').mpr ⟨hls',by rw [hx']; exact hl⟩
    exact ⟨_,add_nonneg hs' ht',hp,by rw [f.evolve _ _ _ hs' ht' hp,hx',S.norm_repeated_hit n hi]; exact hn⟩

theorem stability : f.LS ↔ Often fun r => P r ≤ r := S.ls_iff.trans S.germ.ls_iff

theorem asymptotic : f.LAS ↔ Near fun r => P r < r := S.las_iff.trans S.germ.las_iff

theorem dual {g : Evolution E} {Q : ℝ → ℝ} {b : ℝ}
    (T : Section g Q b) (hinv : Near fun r => P (Q r) = r) : f.LS ↔ ¬g.LAS := by
  have hzero : Tendsto Q (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨δ,hd,hδ⟩ := T.arcs ε he
    filter_upwards [Ioo_mem_nhdsGT (lt_min hd T.germ.radius)] with x hx
    have hxb : x ∈ Ioo 0 b := ⟨hx.1,(lt_min_iff.mp hx.2).2⟩
    have h := (hδ x ⟨hx.1,(lt_min_iff.mp hx.2).1⟩ (T.time x) ⟨(T.time_pos hxb).le,le_rfl⟩).2
    rw [(T.hit x hxb).2, T.norm_ray _ (T.germ.positive _ hxb)] at h
    simpa [Real.dist_eq,abs_of_pos (T.germ.positive _ hxb)] using h
  rw [S.ls_iff,T.las_iff]
  exact S.germ.dual T.germ hinv hzero

end Section
end Plane.Return
