import Plane.FlowLimit

/-!
# The two-pole argument

Work in the chart omitting the pole at infinity. The two geometric
inputs are separated. `LimitConnections` is the Poincaré–Bendixson
conclusion about the regular points of a given limit set. `NoCircuit`
rules out homoclinics at either pole and pairs of opposite connections.
The proof deduces the orientation for the generating orbit without a
finiteness assumption on connecting orbits.
-/

open Set Filter Metric Topology

namespace Plane.Evolution

variable {E : Type*} [NormedAddCommGroup E] {f b : Evolution E}

def Inward (f b : Evolution E) (x : E) := f.Attracted x ∧ b.Escapes x

def JoinsPoles (f b : Evolution E) (x : E) := f.Inward b x ∨ b.Inward f x

def ReachesPole (f : Evolution E) (x : E) := f.Attracted x ∨ f.Escapes x

def LimitConnections (f b : Evolution E) (x : E) : Prop :=
  ∀ y, y ≠ 0 → MapClusterPt y atTop (f.run x) → f.ReachesPole y ∧ b.ReachesPole y

structure NoCircuit (f b : Evolution E) : Prop where
  zero : ∀ x, x ≠ 0 → f.Attracted x → ¬ b.Attracted x
  infinity : ∀ x, x ≠ 0 → f.Escapes x → ¬ b.Escapes x
  opposite : ∀ x y, x ≠ 0 → y ≠ 0 → f.Inward b x → ¬ b.Inward f y

theorem NoCircuit.symm (h : NoCircuit f b) : NoCircuit b f :=
  ⟨fun x hx ha hb => h.zero x hx hb ha,
   fun x hx ha hb => h.infinity x hx hb ha,
   fun x y hx hy ha hb => h.opposite y x hy hx hb ha⟩

theorem NoCircuit.joins (h : NoCircuit f b) {x : E} (hx : x ≠ 0)
    (hf : f.ReachesPole x) (hb : b.ReachesPole x) : f.JoinsPoles b x := by
  rcases hf with ha | he
  · exact .inl ⟨ha,hb.resolve_left (h.zero x hx ha)⟩
  · exact .inr ⟨hb.resolve_right (h.infinity x hx he),he⟩

theorem Attracted.small {x : E} (h : f.Attracted x) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in atTop, ‖f.run x t‖ < r := by
  simpa only [dist_zero_right] using Metric.tendsto_nhds.mp h.2 r hr

theorem Escapes.large {x : E} (h : f.Escapes x) (r : ℝ) :
    ∀ᶠ t in atTop, r < ‖f.run x t‖ := h.2.eventually (eventually_gt_atTop r)

variable [ProperSpace E]

theorem Reverses.reaches_pole (hr : Reverses f b) (hf : f.ForwardComplete)
    (hb : b.ForwardComplete) (hn : NoCircuit f b)
    {x : E} (hp : f.LimitConnections b x) : f.ReachesPole x := by
  rcases hf.pole_or_cluster x with h | ⟨y,hy,hacc⟩
  · exact h
  exfalso
  have hconn : ∀ z, z ≠ 0 → MapClusterPt z atTop (f.run x) → f.JoinsPoles b z :=
    fun z hz ha => hn.joins hz (hp z hz ha).1 (hp z hz ha).2
  have hypos := norm_pos_iff.mpr hy
  rcases hconn y hy hacc with h | h
  · let r := ‖y‖/2
    have hrpos : 0 < r := half_pos hypos
    have hk : IsCompact {z : E | ‖z‖ - r = 0} := by
      simpa [Metric.sphere,dist_zero_right,sub_eq_zero] using isCompact_sphere (0:E) r
    obtain ⟨z,hz,ha,hstay⟩ := hr.limit_boundary hf hb hacc
      (continuous_norm.sub continuous_const) hk (sub_pos.mpr (half_lt_self hypos))
      ((h.1.small hrpos).mono fun _ ht => sub_neg.mpr ht)
    have hz' : z ≠ 0 := norm_pos_iff.mp (hrpos.trans_eq (sub_eq_zero.mp hz).symm)
    have hin : f.Inward b z := (hconn z hz' ha).resolve_right (hn.opposite y z hy hz' h)
    obtain ⟨t,ht,ht'⟩ := ((hin.2.large r).and (eventually_ge_atTop 0)).exists
    exact (not_lt_of_ge (hstay _ ht')) (sub_pos.mpr ht)
  · let r := ‖y‖+1
    have hrpos : 0 < r := by dsimp [r]; positivity
    have hk : IsCompact {z : E | r - ‖z‖ = 0} := by
      simp only [sub_eq_zero]
      simpa [Metric.sphere,dist_zero_right,eq_comm] using isCompact_sphere (0:E) r
    obtain ⟨z,hz,ha,hstay⟩ := hr.limit_boundary hf hb hacc
      (continuous_const.sub continuous_norm) hk (by dsimp [r]; linarith)
      ((h.2.large r).mono fun _ ht => sub_neg.mpr ht)
    have hz' : z ≠ 0 := norm_pos_iff.mp (hrpos.trans_eq (sub_eq_zero.mp hz))
    have hout : b.Inward f z := (hconn z hz' ha).resolve_left (hn.symm.opposite y z hy hz' h)
    obtain ⟨t,ht,ht'⟩ := ((hout.1.small hrpos).and (eventually_ge_atTop 0)).exists
    exact (not_lt_of_ge (hstay _ ht')) (sub_pos.mpr ht)

theorem Reverses.joins_poles (hr : Reverses f b) (hf : f.ForwardComplete)
    (hb : b.ForwardComplete) (hn : NoCircuit f b)
    {x : E} (hx : x ≠ 0) (hp : f.LimitConnections b x) (hm : b.LimitConnections f x) :
    f.JoinsPoles b x :=
  hn.joins hx (hr.reaches_pole hf hb hn hp) (hr.symm.reaches_pole hb hf hn.symm hm)


/-- Stability of the terminal pole follows from backward escape on
arbitrarily small spheres. No rate of escape is required. -/
theorem Reverses.gas_of_inward (hr : Reverses f b)
    (hi : ∀ x, x ≠ 0 → f.Inward b x) : f.GAS := by
  constructor
  · intro ε hε
    refine hr.trap_of_exits hε ?_
    intro x hx
    have hesc := (hi x (norm_pos_iff.mp (hε.trans_eq hx.symm))).2
    obtain ⟨t,ht,ht'⟩ := ((hesc.large ε).and (eventually_ge_atTop 0)).exists
    exact ⟨t,ht',hesc.1 t ht',ht⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      exact ⟨f.origin,tendsto_const_nhds.congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (f.fixed _ ht).symm)⟩
    · exact (hi x hx).1

/-- The two-pole lemma, with the Poincaré–Bendixson and directed
Jordan-curve inputs explicit. -/
theorem Reverses.two_poles (hr : Reverses f b) (hf : f.ForwardComplete)
    (hb : b.ForwardComplete) (hn : NoCircuit f b)
    (hp : ∀ x, x ≠ 0 → f.LimitConnections b x)
    (hm : ∀ x, x ≠ 0 → b.LimitConnections f x) :
    (f.GAS ∧ ∀ x, x ≠ 0 → f.Inward b x) ∨ (b.GAS ∧ ∀ x, x ≠ 0 → b.Inward f x) := by
  have hj (x : E) (hx : x ≠ 0) := hr.joins_poles hf hb hn hx (hp x hx) (hm x hx)
  by_cases hall : ∀ x, x ≠ 0 → f.Inward b x
  · exact .inl ⟨hr.gas_of_inward hall,hall⟩
  push Not at hall
  obtain ⟨x,hx,hx'⟩ := hall
  have hxo := (hj x hx).resolve_left hx'
  have hout : ∀ y, y ≠ 0 → b.Inward f y :=
    fun y hy => (hj y hy).resolve_left (hn.symm.opposite x y hx hy hxo)
  exact .inr ⟨hr.symm.gas_of_inward hout,hout⟩

end Plane.Evolution
