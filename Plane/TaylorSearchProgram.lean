import Plane.TaylorLevel
import Plane.TaylorJumpWalk
import Plane.TaylorTip

/-!
# A signed search through the zero set and the foliation

A frame stores the remaining depth and the Taylor program for the
divided zero set. At every recursive call both Taylor programs are
transformed at the same center.
-/
noncomputable section
namespace Plane.Foliate.TaylorSearch
open Jump (Semi FiniteUse)
open TaylorLevel (Split split_semi)

abbrev Frame := ℕ × ℕ
abbrev Task := Frame × State

def advance (p : Frame) (s : Bool) (k : ℕ) : Frame :=
  (p.1-1,BlowupJet.next p.2 (false,s,k))

def extend (z : Bool) (L : ℕ × State → Prop) (W : Task → Prop) (p : Task) :=
  L (p.1.2,p.2) ∨
    Split (p.1.1-1) (p.1.2,some p.2.1.1) ∧ walkExtra z W advance p

def run (z : Bool) (L : ℕ × State → Prop) (n : ℕ) : Task → Prop :=
  (extend z L)^[n] (fun p => L (p.1.2,p.2))

def root (z : Bool) (L : ℕ × State → Prop) (n e : ℕ) :=
  Split n (e,none) ∧ startExtra z (run z L n) advance ((n+1,e),e)

theorem advance_pr (s : Bool) : Primrec₂ (fun p k => advance p s k) :=
  ((Primrec.nat_sub.comp (Primrec.fst.comp .fst) (.const 1)).pair
    (BlowupJet.next_pr.comp (Primrec.snd.comp .fst)
      ((Primrec.const false).pair ((Primrec.const s).pair .snd)))).to₂

variable {L : ℕ × State → Prop}

theorem extend_finite (z : Bool) (p : Task) : FiniteUse (fun W => extend z L W p) :=
  (FiniteUse.const _).either ((FiniteUse.const _).both (Jump.walk_finite z advance p))

theorem extend_semi (z : Bool) (hl : Semi L) {W : ℕ → Task → Prop}
    (hw : REPred (fun p : ℕ × Task => W p.1 p.2)) :
    Semi (fun p : ℕ × Task => extend z L (W p.1) p.2) := by
  have hf := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := Task))
  have hp := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := Task))
  have hn := Primrec.nat_sub.comp (Primrec.fst.comp hf) (.const 1)
  have hd := Primrec.snd.comp hf
  have hb := Primrec.option_some.comp (Primrec.fst.comp (Primrec.fst.comp hp))
  have hs := split_semi.pre (hn.pair (hd.pair hb))
  exact (hl.pre (hd.pair hp)).either (hs.both
    (Semi.of_re (walkExtra_re (move := advance) (Y := W) z advance_pr hw)))

theorem run_semi (z : Bool) (hl : Semi L) :
    Semi (fun p : ℕ × Task => run z L p.1 p.2) := by
  have hb : Semi (fun p : Task => L (p.1.2,p.2)) :=
    hl.pre ((Primrec.snd.comp .fst).pair .snd)
  exact Jump.iterate (T := extend z L) hb (extend_finite z) (fun {_} => extend_semi z hl)

theorem root_semi (z : Bool) (hl : Semi L) :
    Semi (fun e => ∃ n, root z L n e) := by
  have h := Jump.apply_rule (P := run z L) (T := fun Y => startExtra z Y advance)
    (run_semi z hl) (Jump.start_finite z advance)
    (fun {Y} hy => Semi.of_re (startExtra_re (Y := Y) (move := advance) z advance_pr hy))
  have he := Primrec.fst (α := ℕ) (β := ℕ)
  have hs := split_semi.pre (Primrec.snd.pair (he.pair (.const none)))
  have hv := h.pre (Primrec.snd.pair (((Primrec.succ.comp .snd).pair he).pair he))
  exact Semi.exists (hs.both hv)

end Plane.Foliate.TaylorSearch
