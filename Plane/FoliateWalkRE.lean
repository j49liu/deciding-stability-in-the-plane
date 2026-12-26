import Plane.FoliateWalk
import Plane.FoliateMoveRE

/-!
# The two enumerable searches for a characteristic

Both searches use the same witnesses for a finite grid. On that grid the
positive search checks one compatible child, while the negative search
checks every compatible child. The index of an enumerator for the previous
level is carried through every visit.
-/
noncomputable section
namespace Plane.Foliate
open Euler BlowupJet

variable {α : Type} [Primcodable α] {P : α → Bool → ℕ → Bool → Prop}

private theorem on_grid_re (z : Bool) {w : α → List ℕ} (hw : Primrec w)
    (hp : ∀ s u, REPred (fun p : α × ℕ => P p.1 s p.2 u)) :
    REPred (fun i =>
      if z then (∃ k ∈ w i, ∃ u, P i false k u) ∨ (∃ u, P i true origin u)
      else (∀ k ∈ w i, ∀ u, P i false k u) ∧ (∀ u, P i true origin u)) := by
  have hv (u : Bool) : REPred (fun i => P i true origin u) :=
    Euler.pre (hp true u) (Primrec.id.pair (.const origin))
  cases z
  · change REPred (fun i => (∀ k ∈ w i, ∀ u, P i false k u) ∧ (∀ u, P i true origin u))
    apply both
    · apply Grid.all_re hw
      apply (both (hp false false) (hp false true)).of_eq
      intro p
      simp
    apply (both (hv false) (hv true)).of_eq
    intro p
    simp
  change REPred (fun i => (∃ k ∈ w i, ∃ u, P i false k u) ∨ (∃ u, P i true origin u))
  apply either
  · apply Grid.some_re hw
    apply (either (hp false false) (hp false true)).of_eq
    intro p
    simp
  apply (either (hv false) (hv true)).of_eq
  intro p
  simp

private abbrev Witness := ℕ × Axis.Labels × List ℕ

private def checkGrid (z : Bool) (e : ℕ) (P : Bool → ℕ → Bool → Prop) (q : Witness) :=
  (Axis.Cover false e q.1 true q.2.1 ∨ Axis.Cover false e q.1 false q.2.1) ∧
    Grid.Full q.2.1 q.2.2 ∧
    if z then (∃ k ∈ q.2.2, ∃ u, P false k u) ∨ (∃ u, P true origin u)
    else (∀ k ∈ q.2.2, ∀ u, P false k u) ∧ (∀ u, P true origin u)

private theorem check_grid_re (z : Bool) {e : α → ℕ} {q : α → Witness}
    (he : Primrec e) (hq : Primrec q)
    (hp : ∀ s u, REPred (fun p : α × ℕ => P p.1 s p.2 u)) :
    REPred (fun i => checkGrid z (e i) (P i) (q i)) := by
  have hl := Primrec.snd.comp hq
  have hc (b : Bool) := Axis.cover_re he (Primrec.fst.comp hq) (.const b)
    (Primrec.fst.comp hl) false
  have hw := on_grid_re z (Primrec.snd.comp hl) hp
  exact both (either (hc true) (hc false)) (both (Euler.pre Grid.full_re hl) hw)

theorem gather_re (z : Bool) {e : α → ℕ} (he : Primrec e)
    (hp : ∀ s u, REPred (fun p : α × ℕ => P p.1 s p.2 u)) :
    REPred (fun i => gather z (e i) (P i)) := by
  let d (n : ℕ) := (Encodable.decode (α := Witness) n).getD (0,[],[])
  have hd : Primrec d := Primrec.option_getD.comp .decode (.const _)
  have ht : REPred (fun p : α × ℕ => checkGrid z (e p.1) (P p.1) (d p.2)) := by
    apply check_grid_re (P := fun p : α × ℕ => P p.1) z (he.comp .fst) (hd.comp .snd)
    intro s u
    exact Euler.pre (hp s u) ((Primrec.fst.comp .fst).pair .snd)
  apply (enum_exists (P := fun i n => checkGrid z (e i) (P i) (d n)) ht).of_eq
  intro i
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨(d n).1,(d n).2.1,(d n).2.2,hn⟩
  rintro ⟨m,L,w,h⟩
  refine ⟨Encodable.encode (m,L,w),?_⟩
  simp only [d,Encodable.encodek,Option.getD_some]
  exact h

variable {Y : ℕ → State → Prop}

theorem walk_re (z : Bool) (hy : REPred (fun p : ℕ × State => Y p.1 p.2)) :
    REPred (fun p : ℕ × State => walk z (Y p.1) p.2) := by
  unfold walk
  apply gather_re z (Decision.index.comp (Primrec.fst.comp .snd))
  intro s u
  have hm := (Primrec.snd.comp (Primrec.fst (α := ℕ × State) (β := ℕ))).pair Primrec.snd
  have hb := Euler.pre (blocked_re s u) hm
  have ha := Euler.pre (allowed_re s u) hm
  have hv := visit_re hy s u
  cases z
  · exact either hb hv
  exact both ha hv

theorem start_re (z : Bool) (hy : REPred (fun p : ℕ × State => Y p.1 p.2)) :
    REPred (fun p : ℕ × ℕ => start z (Y p.1) p.2) := by
  unfold start
  exact gather_re z .snd (rootVisit_re hy)

theorem walk_program (z : Bool) {yes no : Eigen.Input → Prop} {Z : State → Prop}
    (hy : REPred yes) (hn : REPred no) (hz : REPred Z) :
    Scalar.Enumerable (fun n => start z ((extendWalk z yes no Z)^[n] Z)) := by
  apply start_re z (Y := fun n => (extendWalk z yes no Z)^[n] Z)
  apply iterate_re hz
  intro Y hY
  exact either (both (Euler.pre hy (Primrec.fst.comp .snd)) (Euler.pre hz .snd))
    (both (Euler.pre hn (Primrec.fst.comp .snd)) (walk_re z hY))

end Plane.Foliate
