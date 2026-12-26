import Plane.ReflectPolynomial
import Plane.LocalQueryTable

/-! # Reflected time reversal for real algebraic coefficient tables -/
noncomputable section
namespace Plane.AlgebraicSeries
open Focal.Exact Evolution.PolynomialChart Finset
open scoped ComplexConjugate

private def opposite (i : ℕ) := algebraicNames.mul (algebraicNames.rat (-1)).choose i

private theorem opposite_comp : Computable opposite :=
  algebraicNames.mul_comp.comp (.const _) .id

private theorem opposite_spec (i : ℕ) :
    algebraicNames.val (opposite i) = -algebraicNames.val i := by
  have h : algebraicNames.val (algebraicNames.rat (-1)).choose = -1 := by
    simpa using (algebraicNames.rat (-1)).choose_spec
  rw [opposite,algebraicNames.mul_spec,h,neg_one_mul]

private def reflectAt (e k : ℕ) :=
  reflectedPair opposite (k.unpair.1-k.unpair.2) (Isolates.atIndex e k.unpair.1 k.unpair.2)

private theorem reflectAt_comp : Computable₂ reflectAt := by
  have h := Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have hp := Primrec.eq.comp (Primrec.nat_mod.comp
    (Primrec.nat_sub.comp (Primrec.fst.comp h) (Primrec.snd.comp h)) (.const 2)) (.const 0)
  have hv := Isolates.at_pr.comp (Primrec.fst.pair h)
  have h₁ := (Primrec.fst.comp hv).to_comp
  have h₂ := (Primrec.snd.comp hv).to_comp
  apply (Computable.cond hp.decide.to_comp
    ((opposite_comp.comp h₁).pair h₂) (h₁.pair (opposite_comp.comp h₂))).of_eq
  intro p
  simp [reflectAt,reflectedPair]

def reflectTable (d e : ℕ) :=
  Encodable.encode ((List.range ((d+1)^2)).map (reflectAt e))

private theorem reflectList_comp :
    Computable (fun p : ℕ × ℕ => (List.range p.1).map (reflectAt p.2)) := by
  apply (Computable.nat_rec (h := fun a t => t.2 ++ [reflectAt a.2 t.1]) .fst (.const [])
    (Primrec.list_append.to_comp.comp (Computable.snd.comp .snd)
      (Primrec.list_cons.to_comp.comp (reflectAt_comp.comp (Computable.snd.comp .fst)
        (Computable.fst.comp .snd)) (.const [])))).of_eq
  intro a
  generalize a.1 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil]
    rw [ih]

theorem reflectTable_comp : Computable₂ reflectTable := by
  have hh : Primrec (fun p : ℕ × ℕ => (p.1+1)^2) := by
    simp only [sq]
    exact Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1))
      (Primrec.nat_add.comp .fst (.const 1))
  exact (Primrec.encode.to_comp.comp (reflectList_comp.comp (hh.pair .snd).to_comp)).to₂

theorem tableField_reflect (d e : ℕ) :
    tableField d (reflectTable d e) = Plane.Return.Rotation.reflect (tableField d e) := by
  apply raw_reflect
  intro n hn i hin
  have hnd := (mem_Icc.mp hn).2
  have hlt : Nat.pair n i < (d+1)^2 :=
    (Nat.pair_lt_max_add_one_sq n i).trans_le
      (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le hnd (hin.trans hnd))) 2)
  have he : Isolates.atIndex (reflectTable d e) n i =
      reflectedPair opposite (n-i) (Isolates.atIndex e n i) := by
    simp only [Isolates.atIndex,Isolates.row,reflectTable,Encodable.encodek,List.getD_eq_getElem?_getD,
      List.getElem?_map,List.getElem?_range hlt,Option.map_some,Option.getD_some,reflectAt,
      Nat.unpair_pair]
  rw [polynomialTable,polynomialTable,he]
  exact reflectedPair_value opposite algebraicNames.val opposite_spec _ _

def variableReflect (e : ℕ) :=
  Nat.pair e.unpair.1 (reflectTable e.unpair.1 e.unpair.2)

theorem variableReflect_comp : Computable variableReflect := by
  have hd := (Primrec.fst.comp Primrec.unpair).to_comp
  have he := (Primrec.snd.comp Primrec.unpair).to_comp
  exact Primrec₂.natPair.to_comp.comp hd (reflectTable_comp.comp hd he)

theorem variableTable_reflect (e : ℕ) :
    variableTable (variableReflect e) = Plane.Return.Rotation.reflect (variableTable e) := by
  simp only [variableTable,variableReflect,Nat.unpair_pair,tableField_reflect]

end Plane.AlgebraicSeries
