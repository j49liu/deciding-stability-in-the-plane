import Plane.ShearSearchDefs

/-! # The bounded signed search with a depth test on every split -/

noncomputable section
namespace Plane.Foliate.Route
open Euler Euler.Net AlgebraicSeries
open Resolve.Arm (branchSplit branchSplit_re)
open Chain (field field_pr)

abbrev Frame := ℕ × Data
abbrev Task := Frame × State

def advance (p : Frame) (s : Bool) (k : ℕ) : Frame := (p.1-1,next p.2 s k)

def initial (e : ℕ) : Data :=
  (BlowupJet.compile Chain.graph_re e,e,field e 0,field e 1)

def extend (z : Bool) (L : Data × State → Prop) (W : Task → Prop) (p : Task) :=
  L (p.1.2,p.2) ∨
    branchSplit (p.1.1-1) (node p.1.2 (some p.2.1.1)) ∧ walkExtra z W advance p

def run (z : Bool) (L : Data × State → Prop) (n : ℕ) : Task → Prop :=
  (extend z L)^[n] (fun p => L (p.1.2,p.2))

def root (z : Bool) (L : Data × State → Prop) (n e : ℕ) :=
  branchSplit n (node (initial e) none) ∧
    startExtra z (run z L n) advance ((n+1,initial e),(initial e).1)

theorem advance_pr (s : Bool) : Primrec₂ (fun p k => advance p s k) :=
  ((Primrec.nat_sub.comp (Primrec.fst.comp .fst) (.const 1)).pair
    ((next_pr s).comp (Primrec.snd.comp .fst) .snd)).to₂

theorem initial_pr : Primrec initial :=
  (BlowupJet.compile_pr Chain.graph_re).pair (Primrec.id.pair
    ((field_pr .id 0).pair (field_pr .id 1)))

theorem node_pr {α : Type} [Primcodable α] {d : α → Data} {a : α → Option Bool}
    (hd : Primrec d) (ha : Primrec a) : Primrec (fun p => node (d p) (a p)) :=
  (Primrec.fst.comp hd).pair ((Primrec.fst.comp (Primrec.snd.comp hd)).pair ha)

variable {L : Data × State → Prop}

theorem extend_re (z : Bool) (hl : REPred L) {W : ℕ → Task → Prop}
    (hw : REPred (fun p : ℕ × Task => W p.1 p.2)) :
    REPred (fun p : ℕ × Task => extend z L (W p.1) p.2) := by
  have hf := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := Task))
  have hp := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := Task))
  have hn := Primrec.nat_sub.comp (Primrec.fst.comp hf) (.const 1)
  have hd := Primrec.snd.comp hf
  have hb := Primrec.option_some.comp (Primrec.fst.comp (Primrec.fst.comp hp))
  have hs := Euler.pre branchSplit_re (hn.pair (node_pr hd hb))
  exact either (Euler.pre hl (hd.pair hp)) (both hs
    (walkExtra_re (move := advance) (Y := W) z advance_pr hw))

theorem run_re (z : Bool) (hl : REPred L) :
    REPred (fun p : ℕ × Task => run z L p.1 p.2) := by
  have hb : REPred (fun p : Task => L (p.1.2,p.2)) :=
    Euler.pre hl ((Primrec.snd.comp .fst).pair .snd)
  exact iterate_re hb (T := extend z L) (fun {_} => extend_re z hl)

theorem root_re (z : Bool) (hl : REPred L) :
    REPred (fun e => ∃ n, root z L n e) := by
  have h := startExtra_re (Y := run z L) (move := advance) z advance_pr (run_re z hl)
  have hi := initial_pr.comp (Primrec.fst (α := ℕ) (β := ℕ))
  have hs := Euler.pre branchSplit_re (Primrec.snd.pair (node_pr hi (.const none)))
  have hv := Euler.pre h (Primrec.snd.pair
    (((Primrec.succ.comp .snd).pair hi).pair (Primrec.fst.comp hi)))
  exact enum_exists (both hs hv)

end Plane.Foliate.Route
