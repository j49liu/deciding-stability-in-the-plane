import Plane.ChainIdealRE

/-!
# Enumeration of closed families of chain polynomials

A span witness is a list of multipliers. Each closure test needs only
two such witnesses and one algebraic equality at the initial values.
-/
noncomputable section
namespace Plane.Chain
open Euler
open Focal.Exact (Known)

theorem times_pr : Primrec₂ times := by
  have h := Primrec.snd (α := Poly × Poly) (β := Word)
  exact Primrec.list_flatMap (g := fun (a : Poly × Poly) (w : Word) => a.2.map (w ++ ·)) .fst
    (Primrec.list_map (g := fun a m => a.2 ++ m) (Primrec.snd.comp .fst)
      (Primrec.list_append.comp (h.comp .fst) .snd).to₂).to₂

private theorem zip_pr : Primrec₂ (fun B C : List Poly => B.zip C) := by
  have h := Primrec.fst (α := List Poly) (β := List Poly)
  have k := Primrec.snd (α := List Poly) (β := List Poly)
  have hn := Primrec.nat_min.comp (Primrec.list_length.comp h) (Primrec.list_length.comp k)
  apply (Primrec.list_map (g := fun (a : List Poly × List Poly) i => (a.1.getD i [],a.2.getD i []))
    (Primrec.list_range.comp hn) (((Primrec.list_getD []).comp (h.comp .fst) .snd).pair
      ((Primrec.list_getD []).comp (k.comp .fst) .snd)).to₂).of_eq
  rintro ⟨B,C⟩
  change (List.range (min B.length C.length)).map (fun i => (B.getD i [], C.getD i [])) = B.zip C
  apply List.ext_getElem
  · simp
  intro i _ hi
  have hm := lt_min_iff.mp (List.length_zip ▸ hi : i < min B.length C.length)
  rw [List.getElem_map,List.getElem_range,List.getElem_zip]
  simp only [List.getD_eq_getElem _ _ hm.1,List.getD_eq_getElem _ _ hm.2]

theorem combo_pr : Primrec₂ combo :=
  Primrec.list_flatten.comp (Primrec.list_map (g := fun _ a => times a.1 a.2) zip_pr
    (times_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂)

variable (HE : REPred (fun a : ℕ × Poly × Poly => Equal a.1 a.2.1 a.2.2))
  {α : Type} [Primcodable α] {e : α → ℕ} {B : α → List Poly} {p : α → Poly}

include HE in
theorem span_re (he : Primrec e) (hb : Primrec B) (hp : Primrec p) :
    REPred (fun a => Span (e a) (B a) (p a)) := by
  unfold Span
  apply enum_exists
  have ht := Primrec.fst (α := α) (β := List Poly)
  have hv := Euler.pre HE ((he.comp ht).pair
    ((hp.comp ht).pair (combo_pr.comp (hb.comp ht) .snd)))
  exact hv

include HE in
theorem closed_re (he : Primrec e) (hb : Primrec B) :
    REPred (fun a => Closed (e a) (B a)) := by
  let q (a : α) (i : ℕ) := (B a).getD i []
  have hp : Primrec (fun a : α × ℕ => q a.1 a.2) :=
    (Primrec.list_getD []).comp (hb.comp .fst) .snd
  have ht := he.comp (Primrec.fst (α := α) (β := ℕ))
  have hs (n : ℕ) := span_re HE ht (hb.comp .fst) (diff_pr ht (.const n) hp)
  apply (enum_all (P := fun a i => value (initial (e a)) (q a i) = 0 ∧
    Span (e a) (B a) (diff (along (e a) 0) (q a i)) ∧
    Span (e a) (B a) (diff (along (e a) 1) (q a i)))
    (Primrec.list_length.comp hb)
    (both ((value_known ht hp).eq_re (Known.zero _)) (both (hs 0) (hs 1)))).of_eq
  intro a
  constructor
  · intro h p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    simpa only [q,List.getD_eq_getElem _ _ hi] using h i hi
  · intro h i hi
    simp only [q,List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)

private theorem mem_re (hb : Primrec B) (hp : Primrec p) :
    REPred (fun a => p a ∈ B a) := by
  apply (Primrec.eq.exists_mem_list.comp hb hp).computablePred.to_re.of_eq
  intro a
  simp

include HE in
theorem witness_re : REPred (fun a : ℕ × Poly => Witness a.1 a.2) := by
  unfold Witness
  apply enum_exists
  exact both (closed_re HE (Primrec.fst.comp .fst) .snd)
    (mem_re .snd (Primrec.snd.comp .fst))

end Plane.Chain
