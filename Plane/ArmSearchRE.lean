import Plane.ArmSearch

/-! # Uniform enumeration of the bounded-depth branch tests -/
noncomputable section
namespace Plane.Resolve.Arm
open Euler AlgebraicSeries BlowupJet

theorem leaf_re : REPred leaf := by
  apply either (Euler.pre clear_re .fst)
  apply both (Primrec.eq.comp (Primrec.snd.comp .snd) (.const (some false))).computablePred.to_re
  apply enum_exists
  apply both (Primrec.nat_lt.comp (.const 0) .snd).computablePred.to_re
  have hv := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst (α := Node) (β := ℕ)))
  have hm := Euler.pre Chain.marked_re (hv.pair .snd)
  exact both (query_re machine_re nonzero_re (Primrec.fst.comp .fst) (.const 0) .snd) hm

variable {α : Type} [Primcodable α] {n r m t : α → ℕ} {p : α → Node}
  {Y : ℕ → Node → Prop}

theorem descend_pr (hp : Primrec p) (s : Bool) (hr : Primrec r) (b : Bool) :
    Primrec (fun a => descend (p a) s (r a) b) := by
  have hc := next_pr.comp (Primrec.fst.comp hp)
    ((Primrec.const false).pair ((Primrec.const s).pair hr))
  have hd := Chain.pull_pr (Primrec.fst.comp (Primrec.snd.comp hp)) (.const s) hr
  have hl := (Primrec.const s).pair ((Primrec.const b).pair hr)
  have hs := Route.status_pr.comp (Primrec.list_cons.comp hl (.const []))
    (Primrec.snd.comp (Primrec.snd.comp hp))
  exact hc.pair (hd.pair hs)

theorem visit_re (hy : REPred (fun z : ℕ × Node => Y z.1 z.2))
    (hn : Primrec n) (hp : Primrec p) (s : Bool) (hr : Primrec r) :
    REPred (fun a => visit (Y (n a)) (p a) s (r a)) := by
  have hb (b : Bool) := both
    (Euler.pre Route.good_re ((Primrec.const s).pair ((Primrec.const b).pair hr)))
    (Euler.pre hy (hn.pair (descend_pr hp s hr b)))
  apply (either (hb false) (hb true)).of_eq
  intro a
  simp [visit]

theorem sides_re (hy : REPred (fun z : ℕ × Node => Y z.1 z.2))
    (hn : Primrec n) (hp : Primrec p) (hm : Primrec m) (ht : Primrec t) :
    REPred (fun a => sides (Y (n a)) (p a) (m a) (t a)) := by
  apply both (visit_re hy hn hp true (.const Foliate.origin))
  apply enum_exists
  apply both (cover_re (hm.comp .fst) (ht.comp .fst) .snd false)
  apply enum_all (Primrec.list_length.comp .snd)
  have hx := Primrec.fst.comp (Primrec.fst (α := α × Candidates) (β := ℕ))
  have hi := (Primrec.list_getD (0,0)).comp
    (Primrec.snd.comp (Primrec.fst (α := α × Candidates) (β := ℕ))) .snd
  exact visit_re hy (hn.comp hx) (hp.comp hx) false (Primrec.fst.comp hi)

theorem extendTree_re (hy : REPred (fun z : ℕ × Node => Y z.1 z.2)) :
    REPred (fun z : ℕ × Node => extendTree (Y z.1) z.2) := by
  apply either (Euler.pre leaf_re .snd)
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

theorem depth_re : Scalar.Enumerable depth := by
  have hh := Foliate.iterate_re leaf_re (T := extendTree) (fun {_} => extendTree_re)
  have hs : Primrec start := (compile_pr Chain.graph_re).pair (Primrec.id.pair (.const none))
  exact Euler.pre hh (Primrec.snd.pair (hs.comp .fst))

end Plane.Resolve.Arm
