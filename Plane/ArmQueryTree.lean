import Plane.ArmQueryBase

/-!
# Two searches through the real blow-up tree

A positive certificate selects a single chart. A negative certificate
covers every finite candidate slope and the vertical direction.
-/

noncomputable section
namespace Plane.Resolve.Arm.Ask
open Euler.Net Chain AlgebraicSeries BlowupJet Filter Topology
open Focal.Exact (algebraicNames)

abbrev Code := Node × Query

def follow (Y : Code → Prop) (p : Code) (s : Bool) (r : ℕ) :=
  visit (fun q => Y (q,p.2.shift)) p.1 s r

def allSides (Y : Code → Prop) (p : Code) (m : ℕ) :=
  ∃ t, Isolates.Valid machine p.1.1 m t ∧
    follow Y p true Foliate.origin ∧ ∃ L : Candidates, Cover m t false L ∧
      ∀ i < L.length, follow Y p false (L.getD i (0,0)).1

def extend (ans : Bool) (L Y : Code → Prop) (p : Code) :=
  L p ∨ ∃ m, OrderAt p.1.1 (false,false,0) m ∧
    if ans then ∃ s r, follow Y p s r else allSides Y p m

def run (ans : Bool) (L : Code → Prop) (n : ℕ) := (extend ans L)^[n] L

def Correct (ans : Bool) (L : Code → Prop) :=
  ∀ {p A F v}, State p A F v → ∀ Q : Query, L (p,Q) ↔
    Done A F p.2.2 ∧ (ans = true ↔ ¬ Miss p.2.2 F (Q.test v))

variable {p : Node} {A : Jet} {F G : GermMap} {v : ℕ → Pt → ℝ} {m n r t : ℕ}
  {s b ans : Bool} {Q : Query} {L : Code → Prop}

theorem State.named (h : State p A F v) {c : ℝ} (hs : s = true → c = 0)
    (ht : Isolates.Valid machine p.1 m t) {w : Candidates} (hw : Cover m t false w)
    (hz : child A m s c (0,0) = 0) : ∃ r, c = algebraicNames.val r ∧
      ((s = true ∧ r = Foliate.origin) ∨
        s = false ∧ ∃ i < w.length, r = (w.getD i (0,0)).1) := by
  cases s
  · obtain ⟨r,hm,he⟩ := hw.mem h.coef ht hz
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨_,he,.inr ⟨rfl,i,hi,by rw [List.getD_eq_getElem _ _ hi]⟩⟩
  exact ⟨_,(hs rfl).trans Foliate.origin_eq.symm,.inl ⟨rfl,rfl⟩⟩

theorem below (hb : Route.Good (s,b,r)) :
    Miss (descend p s r b).2.2 G (Q.shift.test (pullGenerators v s r)) ↔
      Miss (some (incident p.2.2 s (algebraicNames.val r))) G
        (Q.test v ∘ chart s (algebraicNames.val r)) := by
  change Miss (Route.change (s,b,r) p.2.2) _ _ ↔ _
  rw [hb.inc,Query.test_shift]
  rfl

theorem State.sound (h : State p A F v) (hl : Correct ans L)
    (hc : run ans L n (p,Q)) :
    ans = true ↔ ¬ Miss p.2.2 F (Q.test v) := by
  induction n generalizing p A F v Q with
  | zero => exact ((hl h Q).mp hc).2
  | succ n ih =>
    rw [run,Function.iterate_succ_apply',extend] at hc
    rcases hc with hc|⟨m,ho,hc⟩
    · exact ((hl h Q).mp hc).2
    have ho := (program_order h.coef).mp ho
    cases ans
    · simp only [Bool.false_eq_true,ite_false] at hc
      obtain ⟨t,ht,hv,w,hw,hc⟩ := hc
      simp only [Bool.false_eq_true,false_iff,not_not]
      apply miss_of_charts (m := m)
      intro s c hr
      obtain ⟨G,hg,hf⟩ := h.exp.step ho s c
      refine ⟨G,hf,?_⟩
      by_cases hz : child A m s c (0,0) = 0
      · obtain ⟨r,rfl,hu⟩ := h.named hr ht hw hz
        have hh : follow (run false L n) (p,Q) s r := by
          rcases hu with ⟨rfl,rfl⟩|⟨rfl,i,hi,rfl⟩
          · exact hv
          exact hc i hi
        obtain ⟨b,hb,hy⟩ := hh
        apply (below hb).mp
        exact of_not_not fun hn => Bool.false_ne_true ((ih (h.down ho hb hg hf) hy).mpr hn)
      exact miss_clear hg (by rw [hg.center]; exact hz)
    · obtain ⟨s,r,b,hb,hy⟩ := (show ∃ s r, follow (run true L n) (p,Q) s r from hc)
      obtain ⟨G,hg,hf⟩ := h.exp.step ho s (algebraicNames.val r)
      refine ⟨fun _ hm => ?_,fun _ => rfl⟩
      exact (ih (h.down ho hb hg hf) hy).mp rfl ((below hb).mpr (hm.step hb.rule hf))

theorem State.complete (h : State p A F v) (hl : Correct ans L)
    (he : Enough n A F p.2.2) (ha : ans = true ↔ ¬ Miss p.2.2 F (Q.test v)) :
    run ans L n (p,Q) := by
  induction n generalizing p A F v Q with
  | zero => exact (hl h Q).mpr ⟨he,ha⟩
  | succ n ih =>
    rw [run,Function.iterate_succ_apply',extend]
    rw [Enough] at he
    rcases he with hd|⟨_,m,ho,hs⟩
    · exact .inl ((hl h Q).mpr ⟨hd,ha⟩)
    refine .inr ⟨m,(program_order h.coef).mpr ho,?_⟩
    obtain ⟨t,ht⟩ := table_exists h.coef m
    obtain ⟨w,hw⟩ := cover_exists h.coef ht ho false
    have visit_child (s : Bool) (r : ℕ) (hc : s = true → algebraicNames.val r = 0)
        (G : GermMap) (hg : Expansion (child A m s (algebraicNames.val r)) G)
        (hf : ∀ᶠ z in 𝓝 (0:Pt), F (chart s (algebraicNames.val r) z) = z 0 ^ m • G z)
        (hn : Level n (child A m s (algebraicNames.val r)) G
          (incident p.2.2 s (algebraicNames.val r)))
        (ha' : ans = true ↔ ¬ Miss (some (incident p.2.2 s (algebraicNames.val r))) G
          (Q.test v ∘ chart s (algebraicNames.val r))) :
        follow (run ans L n) (p,Q) s r := by
      obtain ⟨b,hb⟩ := good hc
      refine ⟨b,hb,ih (h.down ho hb hg hf) ?_ (ha'.trans (not_congr (below hb)).symm)⟩
      change Enough _ _ _ (Route.change (s,b,r) p.2.2)
      rw [hb.inc,enough_some]
      exact hn
    cases ans
    · have hm : Miss p.2.2 F (Q.test v) := by simpa using ha
      have hv (s : Bool) (r : ℕ) (hc : s = true → algebraicNames.val r = 0) :
          follow (run false L n) (p,Q) s r := by
        obtain ⟨G,hg,hf,hn⟩ := hs s _ hc
        exact visit_child s r hc G hg hf hn
          ⟨fun he => (Bool.false_ne_true he).elim,fun hn => (hn (hm.step hc hf)).elim⟩
      exact ⟨t,ht,hv true _ (fun _ => Foliate.origin_eq),w,hw,fun _ _ => hv false _ (by simp)⟩
    · change ∃ s r, follow (run true L n) (p,Q) s r
      by_contra hno
      apply ha.mp rfl
      apply miss_of_charts (m := m)
      intro s c hc
      obtain ⟨G,hg,hf,hn⟩ := hs s _ hc
      refine ⟨G,hf,?_⟩
      by_cases hz : child A m s c (0,0) = 0
      · obtain ⟨r,rfl,_⟩ := h.named hc ht hw hz
        by_contra hh
        exact hno ⟨s,r,visit_child s r hc G hg hf hn (iff_of_true rfl hh)⟩
      exact miss_clear hg (by rw [hg.center]; exact hz)

end Plane.Resolve.Arm.Ask
