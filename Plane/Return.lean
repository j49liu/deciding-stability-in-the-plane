import Mathlib

/-!
# Local dynamics on a transverse ray

The map is specified on an open interval. Its arbitrary extension outside
the interval is never used to deduce an orbit estimate. ReturnFlow transfers
the decision criteria to a flow once the section data are supplied.
-/

namespace Plane.Return
open Filter Set Topology

/-- The order and continuity data of a local radial return. -/
structure Germ (P : ℝ → ℝ) (a : ℝ) : Prop where
  radius : 0 < a
  positive : ∀ r ∈ Ioo 0 a, 0 < P r
  order : StrictMonoOn P (Ioo 0 a)
  cont : ContinuousOn P (Ioo 0 a)

def LS (P : ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, ∀ n : ℕ, P^[n] r ∈ Ioo 0 ε

def LAS (P : ℝ → ℝ) : Prop :=
  LS P ∧ ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, Tendsto (fun n : ℕ => P^[n] r) atTop (𝓝 0)

def Often (p : ℝ → Prop) : Prop :=
  ∀ ε > (0 : ℝ), ∃ r ∈ Ioo 0 ε, p r

def Near (p : ℝ → Prop) : Prop :=
  ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, p r

theorem not_often_iff {p : ℝ → Prop} : ¬Often p ↔ Near (fun r => ¬ p r) := by
  unfold Often Near
  push Not
  rfl

theorem not_near_iff {p : ℝ → Prop} : ¬Near p ↔ Often (fun r => ¬ p r) := by
  unfold Often Near
  push Not
  rfl

theorem Near.often {p : ℝ → Prop} (h : Near p) : Often p := by
  obtain ⟨δ, hd, h⟩ := h
  intro ε he
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min he hd)
  exact ⟨r, ⟨hr, (lt_min_iff.mp hr').1⟩, h _ ⟨hr,(lt_min_iff.mp hr').2⟩⟩

theorem Near.and {p q : ℝ → Prop} (hp : Near p) (hq : Near q) :
    Near fun x => p x ∧ q x := by
  obtain ⟨δ,hδ,hp⟩ := hp
  obtain ⟨ε,hε,hq⟩ := hq
  exact ⟨min δ ε, lt_min hδ hε, fun x hx =>
    ⟨hp x ⟨hx.1,(lt_min_iff.mp hx.2).1⟩,hq x ⟨hx.1,(lt_min_iff.mp hx.2).2⟩⟩⟩

theorem Near.imp {p q : ℝ → Prop} (hp : Near p) (h : ∀ x, p x → q x) : Near q := by
  obtain ⟨δ,hδ,hp⟩ := hp
  exact ⟨δ,hδ, fun x hx => h x (hp x hx)⟩

variable {P Q : ℝ → ℝ} {a b r : ℝ}

theorem Germ.trapped (g : Germ P a) (hb : b ∈ Ioo 0 a) (hf : P b ≤ b)
    (hr : r ∈ Ioo 0 b) (n : ℕ) : P^[n] r ∈ Ioo 0 b := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h : P^[n] r ∈ Ioo 0 a := ⟨ih.1,lt_trans ih.2 hb.2⟩
    exact ⟨g.positive _ h, (g.order h hb ih.2).trans_le hf⟩

theorem Germ.fixed_of_limit (g : Germ P a) {y : ℝ} (hy : y ∈ Ioo 0 a)
    (ht : Tendsto (fun n : ℕ => P^[n] r) atTop (𝓝 y)) : P y = y := by
  have h := (g.cont.continuousAt (isOpen_Ioo.mem_nhds hy)).tendsto.comp ht
  refine tendsto_nhds_unique h ?_
  simpa only [Function.comp_def, Function.iterate_succ_apply'] using
    (tendsto_add_atTop_iff_nat 1).mpr ht

/-- Equation (8.1). A bounded increasing sequence of iterates would
converge to a positive fixed point. -/
theorem Germ.ls_iff (g : Germ P a) : LS P ↔ Often (fun r => P r ≤ r) := by
  constructor
  · intro hs ε he
    obtain ⟨b,hb,hba⟩ := exists_between (lt_min he g.radius)
    obtain ⟨δ,hδ,hδ'⟩ := hs b hb
    obtain ⟨r,hr,hr'⟩ := exists_between hδ
    have h := hδ' r ⟨hr,hr'⟩
    by_contra! bad
    let s (n : ℕ) := P^[n] r
    have hm : Monotone s := by
      apply monotone_nat_of_le_succ
      intro n
      rw [show s (n+1) = P (s n) from Function.iterate_succ_apply' P n r]
      exact (bad _ ⟨(h n).1, (h n).2.trans (lt_min_iff.mp hba).1⟩).le
    have hbb : BddAbove (range s) := ⟨b, forall_mem_range.mpr fun n => (h n).2.le⟩
    have ht := tendsto_atTop_ciSup hm hbb
    have hl : 0 < ⨆ n, s n := lt_of_lt_of_le hr (hm.ge_of_tendsto ht 0)
    have hu : (⨆ n, s n) ≤ b := le_of_tendsto ht (.of_forall fun n => (h n).2.le)
    exact (bad _ ⟨hl, hu.trans_lt (lt_min_iff.mp hba).1⟩).ne'
      (g.fixed_of_limit (r := r) ⟨hl, hu.trans_lt (lt_min_iff.mp hba).2⟩ ht)
  · intro ho ε he
    obtain ⟨b,⟨hb,hba⟩,hf⟩ := ho _ (lt_min he g.radius)
    refine ⟨b,hb,fun r hr n => ?_⟩
    have h := g.trapped ⟨hb,(lt_min_iff.mp hba).2⟩ hf hr n
    exact ⟨h.1,h.2.trans (lt_min_iff.mp hba).1⟩

theorem Germ.converge (g : Germ P a) (hb : b ≤ a) (hf : ∀ x ∈ Ioo 0 b, P x < x)
    (hr : r ∈ Ioo 0 b) : Tendsto (fun n : ℕ => P^[n] r) atTop (𝓝 0) := by
  let s (n : ℕ) := P^[n] r
  have h (n : ℕ) : s n ∈ Ioo 0 b := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      rw [show s n.succ = P (s n) from Function.iterate_succ_apply' P n r]
      exact ⟨g.positive _ ⟨ih.1,ih.2.trans_le hb⟩, (hf _ ih).trans ih.2⟩
  have hm : Antitone s := by
    apply antitone_nat_of_succ_le
    intro n
    rw [show s (n+1) = P (s n) from Function.iterate_succ_apply' P n r]
    exact (hf _ (h n)).le
  have hbb : BddBelow (range s) := ⟨0, forall_mem_range.mpr fun n => (h n).1.le⟩
  have ht := tendsto_atTop_ciInf hm hbb
  have hl : 0 ≤ ⨅ n, s n := ge_of_tendsto ht (.of_forall fun n => (h n).1.le)
  have hu : (⨅ n, s n) < b := (hm.le_of_tendsto ht 0).trans_lt hr.2
  rcases hl.eq_or_lt with hzero | hpos
  · rw [hzero]
    exact ht
  · exact ((hf _ ⟨hpos,hu⟩).ne
      (g.fixed_of_limit (r := r) ⟨hpos,hu.trans_le hb⟩ ht)).elim

/-- Equation (8.2). -/
theorem Germ.las_iff (g : Germ P a) : LAS P ↔ Near (fun r => P r < r) := by
  constructor
  · rintro ⟨hs,δ,hδ,hc⟩
    obtain ⟨b,hb,hb'⟩ := hs a g.radius
    refine ⟨min δ b,lt_min hδ hb, fun r hr => ?_⟩
    have h := hb' r ⟨hr.1,(lt_min_iff.mp hr.2).2⟩
    have ht := hc r ⟨hr.1,(lt_min_iff.mp hr.2).1⟩
    by_contra! bad
    have hle (n : ℕ) : r ≤ P^[n] r := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact bad.trans (g.order.monotoneOn (h 0) (h n) ih)
    exact (not_le.mpr hr.1) (ge_of_tendsto ht (.of_forall hle))
  · rintro hin
    refine ⟨g.ls_iff.mpr (hin.imp (q := fun r => P r ≤ r) fun _ hr => hr.le).often, ?_⟩
    obtain ⟨δ,hδ,h⟩ := hin
    exact ⟨min δ a,lt_min hδ g.radius,fun r hr =>
      g.converge (min_le_right δ a) (fun x hx => h x ⟨hx.1,(lt_min_iff.mp hx.2).1⟩) hr⟩

theorem near_iff {p : ℝ → Prop} : Near p ↔ ∀ᶠ x in 𝓝[>] (0 : ℝ), p x := by
  rw [eventually_nhdsWithin_iff]
  constructor
  · rintro ⟨δ,hδ,hδ'⟩
    filter_upwards [gt_mem_nhds hδ] with x hx hpos using hδ' _ ⟨hpos,hx⟩
  · intro h
    obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp h
    refine ⟨δ,hδ,fun x hx => h ?_ hx.1⟩
    simpa [Real.dist_eq,abs_of_pos hx.1] using hx.2

theorem Often.congr {p q : ℝ → Prop} (he : Near fun x => p x ↔ q x) :
    Often p ↔ Often q := by
  obtain ⟨d,hd,hde⟩ := he
  constructor <;> intro hh ε he' <;> obtain ⟨x,hx,hx'⟩ := hh _ (lt_min he' hd)
  · exact ⟨x,⟨hx.1,(lt_min_iff.mp hx.2).1⟩,(hde x ⟨hx.1,(lt_min_iff.mp hx.2).2⟩).mp hx'⟩
  · exact ⟨x,⟨hx.1,(lt_min_iff.mp hx.2).1⟩,(hde x ⟨hx.1,(lt_min_iff.mp hx.2).2⟩).mpr hx'⟩

/-- One negative query suffices under local time reversal. -/
theorem Germ.dual (g : Germ P a) (g' : Germ Q b) (h : Near fun r => P (Q r) = r)
    (hzero : Tendsto Q (𝓝[>] 0) (𝓝 0)) : LS P ↔ ¬ LAS Q := by
  rw [g.ls_iff, g'.las_iff, not_near_iff]
  simp only [not_lt]
  apply Often.congr
  rw [near_iff]
  filter_upwards [near_iff.mp h,hzero.eventually (gt_mem_nhds g.radius),
    Ioo_mem_nhdsGT (lt_min g.radius g'.radius)] with x hx hq hx'
  have hxa : x ∈ Ioo 0 a := ⟨hx'.1,(lt_min_iff.mp hx'.2).1⟩
  have hxb : x ∈ Ioo 0 b := ⟨hx'.1,(lt_min_iff.mp hx'.2).2⟩
  simpa only [hx] using (g.order.le_iff_le hxa ⟨g'.positive _ hxb,hq⟩)

/-- Fixed points accumulating at the origin give LS and exclude LAS. -/
theorem Germ.accumulation (g : Germ P a) (ho : Often fun x => P x = x) :
    LS P ∧ ¬ LAS P := by
  rw [g.ls_iff, g.las_iff, not_near_iff]
  constructor <;> intro ε he <;> obtain ⟨x,hx,hf⟩ := ho ε he
  · exact ⟨x,hx,hf.le⟩
  · exact ⟨x,hx,not_lt_of_ge hf.ge⟩

end Plane.Return
