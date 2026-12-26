import Plane.AdaptPlanExists

/-! # The finite chart certificates form an enumerable relation -/
noncomputable section
namespace Plane.Foliate.Adapt
open Euler BlowupJet Eigen

variable {α : Type} [Primcodable α]

theorem below_pr {L : α → Plan} {n : α → ℕ} {p : α → Input}
    (hL : Primrec L) (hn : Primrec n) (hp : Primrec p) :
    PrimrecPred (fun a => Below (L a) (n a) (p a)) := by
  have h : PrimrecRel (fun r : Row => fun a : α => r.1 < n a ∧ r.2.1 = p a) :=
    PrimrecPred.and (Primrec.nat_lt.comp (Primrec.fst.comp .fst) (hn.comp .snd))
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) (hp.comp .snd))
  exact h.exists_mem_list.comp hL .id

def lookup (k : ℕ) := (Encodable.decode (α := Plan × ℕ) k).getD default

theorem lookup_pr : Primrec lookup := Primrec.option_getD.comp .decode (.const _)

theorem link_re (s : Bool) {L : α → Plan} {n : α → ℕ} {r : α → ChildInput}
    (hL : Primrec L) (hn : Primrec n) (hr : Primrec r) :
    REPred (fun a => check s (Below (L a) (n a)) (r a)) := by
  have h := Foliate.check_re (Y := fun k => Below (lookup k).1 (lookup k).2) s
    (below_pr (Primrec.fst.comp (lookup_pr.comp .fst)) (Primrec.snd.comp (lookup_pr.comp .fst))
      .snd).computablePred.to_re
  apply (Euler.pre h ((Primrec.encode.comp (hL.pair hn)).pair hr)).of_eq
  intro a
  simp [lookup]

theorem fan_re {t : α → Table} {e : α → ℕ} {P : α → Bool → ℕ → Prop}
    (ht : Primrec t) (he : Primrec e) (hp : ∀ s, REPred (fun p : α × ℕ => P p.1 s p.2)) :
    REPred (fun a => Fan (t a) (e a) (P a)) := by
  apply both (Euler.pre (table_re false) (he.pair ht))
  apply both (Euler.pre (hp false) (Primrec.id.pair (.const origin)))
  apply both (Euler.pre (hp true) (Primrec.id.pair (.const origin)))
  have hL := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ht))
  apply enum_all (Primrec.list_length.comp hL)
  exact Euler.pre (hp false) (Primrec.fst.pair
    (Primrec.fst.comp ((Primrec.list_getD (0,0)).comp (hL.comp .fst) .snd)))

variable {Z : Input → Prop}

theorem pass_re (hz : REPred Z) :
    REPred (fun p : Plan × Row => Pass Z p.1 p.2) := by
  have hr := Primrec.snd (α := Plan) (β := Row)
  have hn := Primrec.fst.comp hr
  have hi := Primrec.fst.comp (Primrec.snd.comp hr)
  have ht := Primrec.snd.comp (Primrec.snd.comp hr)
  have hb (b : Bool) := (Primrec.eq.comp (Primrec.fst.comp ht) (.const b)).computablePred.to_re
  apply either (both (hb false) (Euler.pre hz hi))
  apply both (hb true)
  apply fan_re (Primrec.snd.comp ht) (Decision.index.comp hi)
  intro s
  exact link_re s (Primrec.fst.comp .fst) (hn.comp .fst)
    ((request_pr s).comp ((hi.comp .fst).pair .snd))

theorem valid_re (hz : REPred Z) : REPred (Valid Z) := by
  apply (enum_all (P := fun L i => Pass Z L (L.getD i default))
    Primrec.list_length (Euler.pre (pass_re hz)
      (Primrec.fst.pair ((Primrec.list_getD default).comp .fst .snd)))).of_eq
  intro L
  constructor
  · intro h r hr
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hr
    simpa only [List.getD_eq_getElem _ _ hn] using h n hn
  intro h n hn
  rw [List.getD_eq_getElem _ _ hn]
  exact h _ (List.getElem_mem hn)

theorem certificate_re (hz : REPred Z) :
    REPred (fun p : ℕ × Certificate => Certificate.Valid Z p.1 p.2) := by
  have hc := Primrec.snd (α := ℕ) (β := Certificate)
  have hl := Primrec.snd.comp (Primrec.snd.comp hc)
  apply both (Euler.pre (valid_re hz) hl)
  apply fan_re (Primrec.fst.comp (Primrec.snd.comp hc)) .fst
  intro s
  exact link_re s (hl.comp .fst) ((Primrec.fst.comp hc).comp .fst)
    ((Primrec.const false).pair ((Primrec.const false).pair ((Primrec.fst.comp .fst).pair .snd)))

end Plane.Foliate.Adapt
