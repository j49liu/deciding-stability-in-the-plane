import Plane.Return

/-!
# Strict signs, hyperbolicity and the crossing set

All hypotheses concern the scalar return on its connected domain.
The isolated-cycle bound used for the revision estimate is separate
from the nonaccumulation alternative needed for convergence alone.
-/
namespace Plane.Return
open Filter Set Topology

def Fixed (P : ℝ → ℝ) (a : ℝ) : Set ℝ := {x | x ∈ Ioo 0 a ∧ P x = x}

def Crossing (P : ℝ → ℝ) (a : ℝ) : Set ℝ :=
  {x | x ∈ Fixed P a ∧ x ∈ closure {y | P y < y} ∧ x ∈ closure {y | y < P y}}

variable {P : ℝ → ℝ} {a b : ℝ}

theorem Germ.dichotomy (g : Germ P a) (h : Near fun x => P x ≠ x) :
    Near (fun x => P x < x) ∨ Near (fun x => x < P x) := by
  obtain ⟨b,hb,h⟩ := h
  let c := min b a
  have hc : 0 < c := lt_min hb g.radius
  have hm : Ioo 0 c ⊆ Ioo 0 a := Ioo_subset_Ioo le_rfl (min_le_right b a)
  have hz (x : ℝ) (hx : x ∈ Ioo 0 c) : P x ≠ x := h x ⟨hx.1,(lt_min_iff.mp hx.2).1⟩
  by_cases hall : ∀ x ∈ Ioo 0 c, P x < x
  · exact Or.inl ⟨c,hc,hall⟩
  push Not at hall
  obtain ⟨y,hy,hy'⟩ := hall
  right
  refine ⟨c,hc, fun x hx => ?_⟩
  by_contra! hbad
  obtain ⟨z,hz',hz''⟩ := isPreconnected_Ioo.intermediate_value₂ hx hy
    (g.cont.mono hm) continuousOn_id hbad hy'
  exact hz z hz' hz''

theorem Germ.no_small_fixed (g : Germ P a) (h : (Fixed P a).Finite) :
    Near (fun r => P r ≠ r) := by
  rw [near_iff]
  have he : (0 : ℝ) ∉ Fixed P a := fun h0 => lt_irrefl _ h0.1.1
  filter_upwards [Ioo_mem_nhdsGT g.radius,
    mem_nhdsWithin_of_mem_nhds (h.isClosed.isOpen_compl.mem_nhds he)] with x hx hx'
  exact fun hf => hx' ⟨hx,hf⟩

lemma Germ.detect_crossing (g : Germ P a) {x : ℝ} (hx : x ∈ Ioo 0 a)
    (hin : x ∈ closure {y | P y < y}) (hout : x ∈ closure {y | y < P y}) :
    x ∈ Crossing P a := by
  refine ⟨⟨hx,?_⟩,hin,hout⟩
  have h := (g.cont.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto
  apply le_antisymm
  · by_contra! hb
    obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hin).and_eventually
      (tendsto_id.eventually_lt h hb)).exists
    exact (lt_asymm hy hy')
  · by_contra! hb
    obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hout).and_eventually
      (h.eventually_lt tendsto_id hb)).exists
    exact (lt_asymm hy hy')

/-- Each observed switch forces a fixed point at which the displacement
changes sign. This also applies if neither neighboring sample belongs to
a monotone piece of the displacement. -/
theorem Germ.crossing_between (g : Germ P a) (h : (Fixed P a).Finite)
    {x y : ℝ} (hx : 0 < x) (hy : y < a) (hxy : x < y)
    (hopp : (P x < x ∧ y < P y) ∨ (x < P x ∧ P y < y)) :
    ∃ z ∈ Ioo x y, z ∈ Crossing P a := by
  let L := {z | P z < z}
  let R := {z | z < P z}
  have hsub : Icc x y ⊆ Ioo 0 a :=
    fun _ hz => ⟨hx.trans_le hz.1,hz.2.trans_lt hy⟩
  have hcov : Icc x y ⊆ closure L ∪ closure R := by
    intro z hz
    rw [← closure_union,mem_closure_iff]
    intro U hu hzu
    have hme : z ∈ ((Fixed P a) \ {z})ᶜ := by simp
    obtain ⟨w,hw,hw',hw''⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (hsub hz).2)).and
      ((hu.eventually_mem hzu).filter_mono nhdsWithin_le_nhds |>.and
        ((h.sdiff.isClosed.isOpen_compl.eventually_mem hme).filter_mono nhdsWithin_le_nhds))).exists
    refine ⟨w,hw',?_⟩
    rcases lt_trichotomy (P w) w with hl|he|hr
    · exact Or.inl hl
    · exact (hw'' ⟨⟨⟨(hsub hz).1.trans hw.1,hw.2⟩,he⟩,ne_of_gt hw.1⟩).elim
    · exact Or.inr hr
  have hx' := left_mem_Icc.mpr hxy.le
  have hy' := right_mem_Icc.mpr hxy.le
  have hw : (Icc x y ∩ closure L).Nonempty ∧ (Icc x y ∩ closure R).Nonempty := by
    rcases hopp with ⟨hl,hr⟩ | ⟨hr,hl⟩
    · exact ⟨⟨x,hx',subset_closure hl⟩,⟨y,hy',subset_closure hr⟩⟩
    · exact ⟨⟨y,hy',subset_closure hl⟩,⟨x,hx',subset_closure hr⟩⟩
  obtain ⟨z,hz,hl,hr⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc
    _ _ isClosed_closure isClosed_closure hcov hw.1 hw.2
  have hcr := g.detect_crossing (hsub hz) hl hr
  have hne : P x ≠ x ∧ P y ≠ y := by
    rcases hopp with ⟨hx'',hy''⟩|⟨hx'',hy''⟩
    · exact ⟨hx''.ne,hy''.ne'⟩
    · exact ⟨hx''.ne',hy''.ne⟩
  exact ⟨z,⟨hz.1.lt_of_ne (by rintro rfl; exact hne.1 hcr.1.2),
    hz.2.lt_of_ne (by rintro rfl; exact hne.2 hcr.1.2)⟩,hcr⟩

/-- The angular case of Theorem 11.2. The precise local assumption used
is that every sufficiently small fixed point is a crossing. -/
theorem Germ.crossing_criteria (g : Germ P a)
    (h : Near fun r => P r = r → r ∈ Crossing P a) :
    (LS P ↔ Often fun r => P r < r) ∧ (LAS P ↔ ¬Often fun r => r < P r) := by
  rw [g.ls_iff,g.las_iff,not_often_iff]
  obtain ⟨d,hd,h⟩ := h
  constructor
  · constructor
    · intro ho ε he
      obtain ⟨r,hr,hr'⟩ := ho _ (lt_min he hd)
      have hre : r ∈ Ioo 0 ε := ⟨hr.1,(lt_min_iff.mp hr.2).1⟩
      rcases hr'.lt_or_eq with hl|he'
      · exact ⟨r,hre,hl⟩
      · exact mem_closure_iff.mp (h r ⟨hr.1,(lt_min_iff.mp hr.2).2⟩ he').2.1
          (Ioo 0 ε) isOpen_Ioo hre
    · intro ho ε he
      obtain ⟨r,hr,hlt⟩ := ho ε he
      exact ⟨r,hr,hlt.le⟩
  · refine ⟨fun ht => ht.imp (fun _ hlt => not_lt.mpr hlt.le),?_⟩
    rintro ⟨δ,hδ,hne⟩
    refine ⟨min δ d,lt_min hδ hd,fun r hr => ?_⟩
    have hrδ : r ∈ Ioo 0 δ := ⟨hr.1,(lt_min_iff.mp hr.2).1⟩
    refine (le_of_not_gt (hne r hrδ)).lt_of_ne ?_
    intro he
    obtain ⟨s,hs,hs'⟩ := mem_closure_iff.mp
      (h r ⟨hr.1,(lt_min_iff.mp hr.2).2⟩ he).2.2 (Ioo 0 δ) isOpen_Ioo hrδ
    exact hne s hs hs'

end Plane.Return
