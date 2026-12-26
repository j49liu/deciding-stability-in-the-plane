import Plane.TaylorLevelDefs
import Plane.TaylorJumpFinite

/-! # The finite calls used by a split and the halting tests at leaves -/
noncomputable section
namespace Plane.Foliate.TaylorLevel
open Euler AlgebraicSeries BlowupJet
open Jump (Semi FiniteUse)
open Resolve (Candidates)

theorem leaf_semi : Semi leaf := by
  unfold leaf
  apply Semi.either (Semi.of_re (Euler.pre Resolve.clear_re .fst))
  apply Semi.both (Semi.of_re (Primrec.eq.comp .snd (.const (some false))).computablePred.to_re)
  apply Semi.exists
  have h (i : Fin 2) := TaylorTip.marker_semi.pre
    ((Primrec.fst.comp (Primrec.fst (α := Node) (β := ℕ))).pair ((Primrec.const i).pair .snd))
  exact (h 0).either (h 1)

section
variable {α : Type} [Primcodable α] {n r m t : α → ℕ} {p : α → Node}
  {Y : ℕ → Node → Prop}

theorem descend_pr (hp : Primrec p) (s : Bool) (hr : Primrec r) (b : Bool) :
    Primrec (fun a => descend (p a) s (r a) b) := by
  have hc := next_pr.comp (Primrec.fst.comp hp)
    ((Primrec.const false).pair ((Primrec.const s).pair hr))
  have hl := (Primrec.const s).pair ((Primrec.const b).pair hr)
  have hs := Resolve.Route.status_pr.comp (Primrec.list_cons.comp hl (.const []))
    (Primrec.snd.comp hp)
  exact hc.pair hs

theorem visit_re (hy : REPred (fun z : ℕ × Node => Y z.1 z.2))
    (hn : Primrec n) (hp : Primrec p) (s : Bool) (hr : Primrec r) :
    REPred (fun a => visit (Y (n a)) (p a) s (r a)) := by
  have hb (b : Bool) := both
    (Euler.pre Resolve.Route.good_re ((Primrec.const s).pair ((Primrec.const b).pair hr)))
    (Euler.pre hy (hn.pair (descend_pr hp s hr b)))
  apply (either (hb false) (hb true)).of_eq
  intro a
  simp [visit]

theorem sides_re (hy : REPred (fun z : ℕ × Node => Y z.1 z.2))
    (hn : Primrec n) (hp : Primrec p) (hm : Primrec m) (ht : Primrec t) :
    REPred (fun a => sides (Y (n a)) (p a) (m a) (t a)) := by
  apply both (visit_re hy hn hp true (.const origin))
  apply enum_exists
  apply both (Resolve.cover_re (hm.comp .fst) (ht.comp .fst) .snd false)
  apply enum_all (Primrec.list_length.comp .snd)
  have hx := Primrec.fst.comp (Primrec.fst (α := α × Candidates) (β := ℕ))
  have hi := (Primrec.list_getD (0,0)).comp
    (Primrec.snd.comp (Primrec.fst (α := α × Candidates) (β := ℕ))) .snd
  exact visit_re hy (hn.comp hx) (hp.comp hx) false (Primrec.fst.comp hi)

theorem branch_re (hy : REPred (fun z : ℕ × Node => Y z.1 z.2)) :
    REPred (fun z : ℕ × Node => branch (Y z.1) z.2) := by
  apply both (query_re machine_re zero_re (Primrec.fst.comp .snd) (.const 0) (.const 0))
  apply enum_exists
  apply both (Euler.pre orderAt_re ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair
    ((Primrec.const (false,false,0)).pair .snd)))
  apply enum_exists
  have hx := Primrec.fst.comp (Primrec.fst (α := (ℕ × Node) × ℕ) (β := ℕ))
  have hn := Primrec.fst.comp hx
  have hp := Primrec.snd.comp hx
  have hm := Primrec.snd.comp (Primrec.fst (α := (ℕ × Node) × ℕ) (β := ℕ))
  exact both (table_re machine_re (Primrec.fst.comp hp) hm .snd) (sides_re hy hn hp hm .snd)

theorem extend_semi (hy : REPred (fun z : ℕ × Node => Y z.1 z.2)) :
    Semi (fun z : ℕ × Node => extendTree (Y z.1) z.2) :=
  (leaf_semi.pre .snd).either (Semi.of_re (branch_re hy))
end

theorem visit_finite (p : Node) (s : Bool) (r : ℕ) :
    FiniteUse (fun Y => visit Y p s r) := by
  unfold visit
  exact FiniteUse.exists fun _ => (FiniteUse.const _).both (FiniteUse.use _)

theorem branch_finite (p : Node) : FiniteUse (fun Y => branch Y p) := by
  unfold branch sides
  apply FiniteUse.both (FiniteUse.const _)
  apply FiniteUse.exists
  intro m
  apply FiniteUse.both (FiniteUse.const _)
  apply FiniteUse.exists
  intro t
  apply FiniteUse.both (FiniteUse.const _)
  apply FiniteUse.both (visit_finite p true origin)
  apply FiniteUse.exists
  intro w
  exact (FiniteUse.const _).both (FiniteUse.all (fun _ => visit_finite _ _ _) _)

theorem extend_finite (p : Node) : FiniteUse (fun Y => extendTree Y p) :=
  (FiniteUse.const (leaf p)).either (branch_finite p)

end Plane.Foliate.TaylorLevel
