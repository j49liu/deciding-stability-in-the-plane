import Plane.ShearTip

/-! # A uniform endpoint search at regular points and marked curves -/
noncomputable section
namespace Plane.Foliate.Route
open Euler Euler.Net Filter Topology AlgebraicSeries BlowupJet
open Chain (Poly)
open Resolve (Jet GermMap Expansion Clear clear_re)

def leaf (z : Bool) (Y : State → Prop) (p : Data × State) :=
  (Clear p.1.1 ∧ Y p.2) ∨ p.2.1.1 = false ∧
    ∃ t : Poly × ℕ × ℕ × ℕ, markTest p.1 t.1 t.2.1 t.2.2.1 ∧
      orderTest p.1.2.1 t.1 t.2.1 p.1.2.2 t.2.2.2 ∧
      ∃ y, tip z Y p.1 p.2 t.1 t.2.1 t.2.2.2 y

variable {Y : State → Prop} {z : Bool}

theorem leaf_correct (hy : LocalSearch z Y) : Correct z (leaf z Y) := by
  intro d b v B H A F h e hc x y r i j hx ht
  have hu : Clear d.1 ↔ H 0 ≠ 0 := by
    exact (query_nonzero h.base.coef _ _).trans (by rw [h.base.exp.center])
  constructor
  · rintro (⟨hh,h₁⟩|⟨hb,⟨Q,a,m,k⟩,hm,hk,h₁⟩)
    · have hn := hu.mp hh
      exact ⟨.inl hn,(hy h.exp (h.linked.clear h.base.exp hn) b hc x y r i j hx ht).mp h₁⟩
    change b = false at hb
    subst b
    obtain ⟨P,ψ,hq,hm⟩ := h.markTest hm
    have hg : Graph F ψ := h.linked.mark h.base.exp hm
    have hk' := (orderTest_iff hq h.raw h.exp).mp hk
    exact ⟨.inr ⟨rfl,m,ψ,hm⟩,(tip_iff (b := y) hy h hc hx hq hg hk' r i j).mp h₁⟩
  rintro ⟨hn,h₁⟩
  rcases hn with hn|⟨rfl,m,ψ,hm⟩
  · exact .inl ⟨hu.mpr hn,
      (hy h.exp (h.linked.clear h.base.exp hn) b hc x y r i j hx ht).mpr h₁⟩
  obtain ⟨Q,a,P,hq,hw⟩ := h.name hm
  have hg : Graph F ψ := h.linked.mark h.base.exp hm
  obtain ⟨k,hk⟩ := hg.exact h.exp hw.curve hw.origin h.axis
  exact .inr ⟨rfl,(Q,a,m,k),hq,(orderTest_iff hw h.raw h.exp).mpr hk,
    (tip_iff (b := y) hy h hc hx hw hg hk r i j).mpr h₁⟩

variable {α : Type} [Primcodable α] {d : α → Data} {s : α → State}
  {Q : α → Poly} {a k : α → ℕ}

theorem testSides_re (z : Bool) (hy : REPred Y) {x r i : α → Bool} {g : α → ℕ}
    (hx : Primrec x) (y : Bool) (hr : Primrec r) (hi : Primrec i) (hk : Primrec k)
    (hg : Primrec g) : REPred (fun t => testSides z Y (x t) y (r t) (i t) (k t) (g t)) := by
  have hh (u : Bool) := Euler.pre hy (((Primrec.const true).pair
    (hx.pair ((Primrec.const y).pair hg))).pair
    ((turn_pr hr (Primrec.nat_sub.comp hk (.const 1)) false u).pair (hi.pair (.const u))))
  cases z
  · exact both (hh false) (hh true)
  exact either (hh false) (hh true)

theorem tip_re (z : Bool) (hy : REPred Y) (hd : Primrec d) (hs : Primrec s)
    (hQ : Primrec Q) (ha : Primrec a) (hk : Primrec k) (y : Bool) :
    REPred (fun t => tip z Y (d t) (s t) (Q t) (a t) (k t) y) := by
  have he := Primrec.fst.comp (Primrec.snd.comp hd)
  have hp := Primrec.snd.comp (Primrec.snd.comp hd)
  have hh := Primrec.snd.comp (Primrec.fst.comp hs)
  have ht := Primrec.snd.comp hs
  have hh' := Primrec.snd.comp (Primrec.snd.comp hh)
  have hg := ShearJet.drop_pr.comp (ShearJet.recode_pr hh' he hQ ha) hk
  exact both (tangentTest_re he hQ ha hp hk y)
    (testSides_re z hy (Primrec.fst.comp hh) y (Primrec.fst.comp ht)
      (Primrec.fst.comp (Primrec.snd.comp ht)) hk hg)

theorem leaf_re (z : Bool) (hy : REPred Y) : REPred (leaf z Y) := by
  apply either (both (Euler.pre clear_re (Primrec.fst.comp .fst)) (Euler.pre hy .snd))
  apply both (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp .snd))
    (.const false)).computablePred.to_re
  apply enum_exists
  have h := Primrec.fst (α := Data × State) (β := Poly × ℕ × ℕ × ℕ)
  have hd := Primrec.fst.comp h
  have hs := Primrec.snd.comp h
  have ht := Primrec.snd (α := Data × State) (β := Poly × ℕ × ℕ × ℕ)
  have hq := Primrec.fst.comp ht
  have ha := Primrec.fst.comp (Primrec.snd.comp ht)
  have hw := Primrec.snd.comp (Primrec.snd.comp ht)
  have hk := Primrec.snd.comp hw
  apply both (markTest_re hd hq ha (Primrec.fst.comp hw))
  apply both (orderTest_re (Primrec.fst.comp (Primrec.snd.comp hd)) hq ha
    (Primrec.snd.comp (Primrec.snd.comp hd)) hk)
  have hh := tip_re z hy hd hs hq ha hk
  apply (either (hh false) (hh true)).of_eq
  intro t
  simp

end Plane.Foliate.Route
