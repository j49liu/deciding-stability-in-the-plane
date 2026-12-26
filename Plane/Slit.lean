import Plane.ReturnLocal
import Plane.CycleWindow

/-!
# Certifying the sign of a first return

A short departure arc has strictly positive normal velocity. The middle
arc misses the closed slit. A short arrival interval brackets a zero of
the normal coordinate, and its entire tangential range passes the test.
-/
noncomputable section
namespace Plane.Slit
open Filter Set Topology Evolution Return
open scoped ComplexConjugate

def pt (v : ℂ) (r : ℝ) := (r:ℂ) * v
def proj (v z : ℂ) := (z * conj v).re
def side (v z : ℂ) := (z * conj v).im

structure Data (f : Evolution ℂ) (F : ℂ → ℂ) (v : ℂ) (r T y : ℝ) : Prop where
  unit : ‖v‖ = 1
  start : 0 < r
  pos : 0 < T
  live : f.live (pt v r) T
  hit : f.run (pt v r) T = pt v y
  target : 0 < y
  first : ∀ t ∈ Ioo 0 T, ∀ s > 0, f.run (pt v r) t ≠ pt v s
  depart : 0 < Cycle.speed F v (pt v r)
  arrive : 0 < Cycle.speed F v (pt v y)

variable {f : Evolution ℂ} {F : ℂ → ℂ} {v x : ℂ} {T r y : ℝ}

theorem coordinates (h : ‖v‖ = 1) (r : ℝ) :
    proj v (pt v r) = r ∧ side v (pt v r) = 0 := by
  simp [proj,side,pt,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]

theorem recover (h : ‖v‖ = 1) (hx : side v x = 0) : x = pt v (proj v x) := by
  have he : (proj v x : ℂ) = x * conj v := by
    apply Complex.ext
    · rfl
    exact hx.symm
  rw [pt,he,mul_assoc,mul_comm (conj v),Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  simp

theorem side_deriv (hd : f.Solves F) (ht : 0 ≤ T) (hl : f.live x T) :
    HasDerivAt (fun t => side v (f.run x t)) (Cycle.speed F v (f.run x T)) T :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt T ((hd x T ht hl).mul_const (conj v))

theorem side_change (hd : f.Solves F) (ht : 0 ≤ T) (hl : f.live x T)
    (hz : side v (f.run x T) = 0) (hs : 0 < Cycle.speed F v (f.run x T)) :
    ∀ᶠ t in 𝓝 T, (t < T → side v (f.run x t) < 0) ∧
      (T < t → 0 < side v (f.run x t)) := by
  have h := side_deriv (v := v) hd ht hl
  filter_upwards [eventually_nhdsWithin_iff.mp
    (h.tendsto_slope.eventually (lt_mem_nhds hs))] with t hi
  by_cases hn : t = T
  · subst t; simp
  have hm := hi hn
  rw [slope_def_field,hz,sub_zero] at hm
  constructor
  · intro hlt
    exact (div_pos_iff.mp hm).resolve_left (fun h => (sub_neg.mpr hlt).not_ge h.2.le) |>.1
  · intro hlt
    exact (div_pos_iff.mp hm).resolve_right (fun h => (sub_pos.mpr hlt).not_ge h.2.le) |>.1

def Bracket (f : Evolution ℂ) (v x : ℂ) (G : ℝ → Prop) (m u : ℝ) : Prop :=
  m < u ∧ 0 < m ∧ side v (f.run x m) < 0 ∧ 0 < side v (f.run x u) ∧
  ∀ t ∈ Icc m u, f.live x t ∧ 0 < proj v (f.run x t) ∧ G (proj v (f.run x t))

def Cert (f : Evolution ℂ) (F : ℂ → ℂ) (v : ℂ) (r : ℝ) (G : ℝ → Prop)
    (l m u : ℝ) : Prop :=
  0 < l ∧ l < m ∧ Bracket f v (pt v r) G m u ∧
  (∀ t ∈ Icc 0 l, f.live (pt v r) t ∧ 0 < Cycle.speed F v (f.run (pt v r) t)) ∧
  (∀ t ∈ Icc l m, f.live (pt v r) t ∧
    (side v (f.run (pt v r) t) ≠ 0 ∨ proj v (f.run (pt v r) t) < 0))

variable {G : ℝ → Prop} {l m u : ℝ}

theorem Bracket.root (h : Bracket f v x G m u) (hv : ‖v‖ = 1) (hd : f.Solves F) :
    ∃ t ∈ Icc m u, ∃ s > 0, G s ∧ f.run x t = pt v s := by
  obtain ⟨hu,hm,h₁,h₂,ha⟩ := h
  have hc : ContinuousOn (fun t => side v (f.run x t)) (Icc m u) :=
    fun t ht => (side_deriv hd (hm.le.trans ht.1) (ha t ht).1).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hu.le hc ⟨h₁.le,h₂.le⟩
  exact ⟨t,ht,_,(ha t ht).2.1,(ha t ht).2.2,recover hv he⟩

theorem sound (D : Data f F v r T y) (hd : f.Solves F)
    (h : Cert f F v r G l m u) : G y := by
  obtain ⟨hl,hm,hb,h₁,h₂⟩ := h
  obtain ⟨t,ht,s,hs,_,he⟩ := hb.root D.unit hd
  have hu : T ≤ u := le_trans (le_of_not_gt fun h =>
    D.first t ⟨hb.2.1.trans_le ht.1,h⟩ s hs he) ht.2
  have hz : side v (f.run (pt v r) T) = 0 := by rw [D.hit,(coordinates D.unit _).2]
  have hp : proj v (f.run (pt v r) T) = y := by rw [D.hit,(coordinates D.unit _).1]
  have hm' : m ≤ T := by
    by_contra! ht'
    rcases le_total l T with h|h
    · exact ((h₂ T ⟨h,ht'.le⟩).2.resolve_left (not_not.mpr hz)).not_ge (hp.symm ▸ D.target.le)
    have hc : ContinuousOn (fun t => side v (f.run (pt v r) t)) (Icc 0 l) :=
      fun t ht => (side_deriv hd ht.1 (h₁ t ht).1).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn (fun t => side v (f.run (pt v r) t)) (Icc 0 l) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
      intro t ht
      have ht' := interior_subset ht
      rw [(side_deriv (v := v) hd ht'.1 (h₁ _ ht').1).deriv]
      exact (h₁ _ ht').2
    have hb' := hmono (left_mem_Icc.mpr hl.le) ⟨D.pos.le,h⟩ D.pos
    dsimp only at hb'
    rw [f.start,(coordinates D.unit _).2,hz] at hb'
    exact lt_irrefl _ hb'
  rw [← hp]
  exact (hb.2.2.2.2 T ⟨hm',hu⟩).2.2

end Plane.Slit
