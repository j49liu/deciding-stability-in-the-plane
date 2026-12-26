import Plane.BranchTest
import Plane.BranchRelationSeries

/-! # Uniform enumeration of the two implicit branch tests -/

noncomputable section
namespace Plane.Branch
open Chain Euler
open Focal.Exact (Known algebraicNames)
open Isolates.Level (read)

private theorem graph_aux {α : Type} [Primcodable α] {l i j : α → ℕ} {c : α → Isolates.Coeff}
    (hl : Primrec l) (hi : Primrec i) (hj : Primrec j) (hc : Primrec c) :
    REPred (fun z => graph (l z) (i z) (j z) (c z)) := by
  unfold graph
  apply enum_exists
  apply enum_exists
  have hw := Primrec.fst (α := α × Isolates.Coeff) (β := Isolates.Coeff)
  have hz := Primrec.fst.comp hw
  have hx := Primrec.snd.comp hw
  have hy := Primrec.snd (α := α × Isolates.Coeff) (β := Isolates.Coeff)
  have hp := Primrec.unpair.comp (hl.comp hz)
  have he := Primrec.fst.comp hp
  have ha := Primrec.nat_add.comp (hi.comp hz) (Primrec.snd.comp hp)
  have hg := Chain.graph_re
  unfold Isolates.Enumerable at hg
  apply both (Euler.pre hg (he.pair ((hi.comp hz).pair ((hj.comp hz).pair hx))))
  apply both (Euler.pre hg (he.pair (ha.pair ((hj.comp hz).pair hy))))
  exact (Primrec.eq.comp (hc.comp hz) ((Primrec.fst.comp hx).pair
    (Primrec.snd.comp hy))).computablePred.to_re

theorem graph_re : Isolates.Enumerable graph := by
  have hp := Primrec.snd (α := ℕ) (β := ℕ × ℕ × Isolates.Coeff)
  have hq := Primrec.snd.comp hp
  exact graph_aux .fst (Primrec.fst.comp hp) (Primrec.fst.comp hq) (Primrec.snd.comp hq)

variable {α : Type} [Primcodable α] {e a n b m T : α → ℕ} {A B : α → Poly}
  {C : α → List Poly} {d : α → Poly → Poly}

theorem encode_pr (he : Primrec e) (hA : Primrec A) (hB : Primrec B) (ha : Primrec a) :
    Primrec (fun z => encode (e z) (A z) (B z) (a z)) :=
  Primrec₂.natPair.comp (Primrec.encode.comp
    ((Primrec.fst.comp (get_pr.comp he)).pair (hB.pair hA))) ha

theorem hit_re (he : Primrec e) (hA : Primrec A) (hB : Primrec B)
    (ha : Primrec a) (hn : Primrec n) (hb : Primrec b) :
    REPred (fun z => Hit (e z) (A z) (B z) (a z) (n z) (b z)) :=
  coeff_re graph_re (encode_pr he hA hB ha) hn hb

theorem lead_re (he : Primrec e) (hA : Primrec A) (ha : Primrec a) (hb : Primrec b) :
    REPred (fun z => Lead (e z) (A z) (a z) (b z)) := by
  unfold Lead
  apply enum_exists
  apply enum_exists
  have hz := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have hx := Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have hy := Primrec.snd (α := α × ℕ) (β := ℕ)
  have hd (s : ℕ) := (diff_pr he (.const s) hA).comp hz
  apply both (hit_re (he.comp hz) (hA.comp hz) (hd 1) (ha.comp hz) (ha.comp hz) hx)
  apply both (hit_re (he.comp hz) (hA.comp hz) (hd 0) (ha.comp hz) (ha.comp hz) hy)
  exact ((Known.code algebraicNames hx).sub (Known.code _ hy)).eq_re
    (Known.code _ (hb.comp hz))

theorem table_re (he : Primrec e) (hA : Primrec A) (ha : Primrec a) (hm : Primrec m)
    (hc : Primrec C) (ht : Primrec T) :
    REPred (fun z => Table (e z) (A z) (a z) (m z) (C z) (T z)) := by
  unfold Table
  apply enum_all (Primrec.succ.comp hm)
  apply enum_all ((Primrec.succ.comp (Primrec.nat_mul.comp hm ha)).comp .fst)
  have hz := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have hi := Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have hx := Isolates.at_pr.comp ((ht.comp hz).pair (hi.pair .snd))
  exact hit_re (he.comp hz) (hA.comp hz) (coeffPoly_pr (hc.comp hz) (hm.comp hz) hi)
    (ha.comp hz) .snd (Primrec.fst.comp hx)

private theorem zeros_re (he : Primrec e) (hA : Primrec A) (hB : Primrec B)
    (ha : Primrec a) (hn : Primrec n) :
    REPred (fun z => ∀ j < n z, ∃ x, Hit (e z) (A z) (B z) (a z) j x ∧ read x = 0) := by
  apply enum_all hn
  apply enum_exists
  have hz := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  exact both (hit_re (he.comp hz) (hA.comp hz) (hB.comp hz) (ha.comp hz)
    (Primrec.snd.comp .fst) .snd) ((Known.code algebraicNames .snd).eq_re (Known.zero _))

theorem accept_re (he : Primrec e) (hA : Primrec A) (hB : Primrec B)
    (ha : Primrec a) (hd : Primrec₂ d) :
    REPred (fun z => Accept (e z) (A z) (B z) (a z) (d z)) := by
  unfold Accept
  iterate 5 apply enum_exists
  have h₁ := Primrec.fst (α := (((α × ℕ) × List Poly) × ℕ) × ℕ) (β := ℕ)
  have h₂ := Primrec.fst.comp h₁
  have h₃ := Primrec.fst.comp h₂
  have h₄ := Primrec.fst.comp h₃
  have hz := Primrec.fst.comp h₄
  have hm := Primrec.snd.comp h₄
  have hc := Primrec.snd.comp h₃
  have ht := Primrec.snd.comp h₂
  have hb := Primrec.snd.comp h₁
  have hd' := (hd.comp (hz.comp (Primrec.fst (β := Poly))) .snd).to₂
  apply both (monic_re (he.comp hz) hd' (hB.comp hz) hm hc)
  apply both (table_re (he.comp hz) (hA.comp hz) (ha.comp hz) hm hc ht)
  apply both (lead_re (he.comp hz) (hA.comp hz) (ha.comp hz) hb)
  apply both (check_family_re hm (ha.comp hz) ht hb .snd)
  exact zeros_re (he.comp hz) (hA.comp hz) (hB.comp hz) (ha.comp hz) .snd

theorem reject_re (he : Primrec e) (hA : Primrec A) (hB : Primrec B) (ha : Primrec a) :
    REPred (fun z => Reject (e z) (A z) (B z) (a z)) := by
  unfold Reject
  apply enum_exists
  apply enum_exists
  have hz := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  exact both (hit_re (he.comp hz) (hA.comp hz) (hB.comp hz) (ha.comp hz)
    (Primrec.snd.comp .fst) .snd) ((Known.code algebraicNames .snd).ne_re (Known.zero _))

end Plane.Branch
