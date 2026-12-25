import Plane.ReturnCases
import Scalar.Hierarchy

/-!
# Hyperbolic fixed points of an angular return

These results separate the derivative test and the rational witnesses for
strict signs from the representation of an effective field.
-/

namespace Plane.Return
open Filter Set Topology Scalar

variable {P : ℝ → ℝ} {a x : ℝ}

def Hyperbolic (P : ℝ → ℝ) (r : ℝ) : Prop := ∃ d ≠ (1 : ℝ), HasDerivAt P d r

theorem Hyperbolic.crossing (h : Hyperbolic P x) (hx : x ∈ Fixed P a) :
    x ∈ Crossing P a := by
  obtain ⟨d,hd,hp⟩ := h
  have hl : Tendsto id (𝓝[<] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : Tendsto id (𝓝[>] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h' := hp.tendsto_slope
  have he := hx.2
  refine ⟨hx,?_⟩
  rcases hd.lt_or_gt with hneg|hpos
  · have hs := h'.eventually (gt_mem_nhds hneg)
    refine ⟨mem_closure_of_tendsto hr ?_,mem_closure_of_tendsto hl ?_⟩
    · filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE x),self_mem_nhdsWithin] with y hy hy'
      change slope P x y < 1 at hy
      rw [slope_def_field,he,div_lt_iff₀ (sub_pos.mpr (mem_Ioi.mp hy')),one_mul] at hy
      exact (sub_lt_sub_iff_right x).mp hy
    · filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE x),self_mem_nhdsWithin] with y hy hy'
      change slope P x y < 1 at hy
      rw [slope_def_field,he,div_lt_iff_of_neg (sub_neg.mpr (mem_Iio.mp hy')),one_mul] at hy
      exact (sub_lt_sub_iff_right x).mp hy
  · have hs := h'.eventually (lt_mem_nhds hpos)
    refine ⟨mem_closure_of_tendsto hl ?_,mem_closure_of_tendsto hr ?_⟩
    · filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE x),self_mem_nhdsWithin] with y hy hy'
      change 1 < slope P x y at hy
      rw [slope_def_field,he,lt_div_iff_of_neg (sub_neg.mpr (mem_Iio.mp hy')),one_mul] at hy
      exact (sub_lt_sub_iff_right x).mp hy
    · filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE x),self_mem_nhdsWithin] with y hy hy'
      change 1 < slope P x y at hy
      rw [slope_def_field,he,lt_div_iff₀ (sub_pos.mpr (mem_Ioi.mp hy')),one_mul] at hy
      exact (sub_lt_sub_iff_right x).mp hy

theorem Germ.hyperbolic (g : Germ P a)
    (h : Near fun r => P r = r → Hyperbolic P r) :
    (LS P ↔ Often (fun r => P r < r)) ∧ (LAS P ↔ ¬ Often (fun r => r < P r)) := by
  apply g.crossing_criteria
  rw [near_iff]
  filter_upwards [near_iff.mp h,Ioo_mem_nhdsGT g.radius] with r hr hr' he using
    (hr he).crossing ⟨hr',he⟩

def Witness (p : ℝ → Prop) (a : ℝ) (n : ℕ) : Prop :=
  ∃ q : ℚ, (q : ℝ) ∈ Ioo 0 (min a (1 / (n + 1 : ℝ))) ∧ p q

theorem often_iff_witness {p : ℝ → Prop} (ha : 0 < a)
    (hp : ∀ r ∈ Ioo 0 a, p r → ∀ᶠ s in 𝓝 r, p s) :
    Often p ↔ ∀ n, Witness p a n := by
  constructor
  · intro ho n
    let b := min a (1 / (n + 1 : ℝ))
    have hb : 0 < b := lt_min ha (by positivity)
    obtain ⟨r,hr,hr'⟩ := ho b hb
    have hra : r ∈ Ioo 0 a := ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
    have hu := (isOpen_Ioo.eventually_mem hr).and (hp r hra hr')
    obtain ⟨s,hs,hs',hrs⟩ := mem_nhds_iff.mp hu
    obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open hs' ⟨r,hrs⟩
    exact ⟨q,hs hq⟩
  · intro h ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    obtain ⟨q,hq,hq'⟩ := h n
    exact ⟨q,⟨hq.1,((lt_min_iff.mp hq.2).2).trans hn⟩,hq'⟩

theorem Germ.rational_tests (g : Germ P a) (h : Near fun r => P r = r → Hyperbolic P r) :
    (LS P ↔ ∀ n, Witness (fun r => P r < r) a n) ∧
      (LAS P ↔ ∃ n, ¬Witness (fun r => r < P r) a n) := by
  have hc := fun (x : ℝ) (hx : x ∈ Ioo 0 a) =>
    (g.cont.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto
  rw [(g.hyperbolic h).1,(g.hyperbolic h).2,← not_forall]
  exact ⟨often_iff_witness g.radius (fun x hx ht => (hc x hx).eventually_lt tendsto_id ht),
    not_congr (often_iff_witness g.radius (fun x hx ht => tendsto_id.eventually_lt (hc x hx) ht))⟩

/-- Relative upper bounds on a promised family with effective strict tests.
The two arithmetical predicates are total extensions to arbitrary inputs. -/
theorem angular_upper {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → Evolution E) (D : ℕ → Prop) (P : ℕ → ℝ → ℝ) (a : ℕ → ℝ)
    (sectionData : ∀ e, D e → Section (f e) (P e) (a e))
    (hyp : ∀ e, D e → Near fun r => P e r = r → Hyperbolic (P e) r)
    {L R : ℕ → ℕ → Prop} (hl : Enumerable L) (hr : Enumerable R)
    (hin : ∀ e, D e → ∀ n, L e n ↔ Witness (fun r => P e r < r) (a e) n)
    (hout : ∀ e, D e → ∀ n, R e n ↔ Witness (fun r => r < P e r) (a e) n) :
    ∃ S T : ℕ → Prop, PiTwo S ∧ SigmaTwo T ∧
      ∀ e, D e → ((f e).LS ↔ S e) ∧ ((f e).LAS ↔ T e) := by
  refine ⟨fun e => ∀ n, L e n,fun e => ∃ n, ¬R e n,⟨L,hl,fun _ => not_forall⟩,
    ⟨R,hr,fun _ => Iff.rfl⟩,fun e he => ?_⟩
  let s := sectionData e he
  have ht := s.germ.rational_tests (hyp e he)
  rw [s.ls_iff,s.las_iff,ht.1,ht.2]
  exact ⟨forall_congr' (fun n => (hin e he n).symm),
    exists_congr (fun n => not_congr (hout e he n).symm)⟩

end Plane.Return
