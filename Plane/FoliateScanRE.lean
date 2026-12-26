import Plane.FoliateScan

noncomputable section
namespace Plane.Foliate
open Euler BlowupJet

set_option maxHeartbeats 650000 in
theorem scan_re {α : Type} [Primcodable α] {e : α → ℕ} {P : α → Bool → ℕ → Prop}
    (he : Primrec e) (hp : ∀ s, REPred (fun z : α × ℕ => P z.1 s z.2)) :
    REPred (fun x => Scan (e x) (P x)) := by
  apply both (Euler.pre (hp false) (Primrec.id.pair (.const origin)))
  apply both (Euler.pre (hp true) (Primrec.id.pair (.const origin)))
  apply enum_exists
  apply enum_exists
  have ha := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := Axis.Labels))
  have hb := Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := Axis.Labels))
  have hc (b : Bool) := Axis.cover_re (he.comp ha) hb (.const b) .snd false
  have hU := either (hc true) (hc false)
  apply both hU
  apply enum_all (Primrec.list_length.comp .snd)
  exact Euler.pre (hp false) ((ha.comp .fst).pair
    (Primrec.fst.comp ((Primrec.list_getD (0,0)).comp (Primrec.snd.comp .fst) .snd)))

end Plane.Foliate
