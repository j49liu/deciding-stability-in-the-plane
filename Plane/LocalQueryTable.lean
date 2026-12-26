import Plane.LocalQueryPolynomial

/-! # Reversing polynomial tables with real algebraic coefficients -/
noncomputable section
namespace Plane.AlgebraicSeries
open Escape Focal.Exact Evolution.PolynomialChart Finset

private def negScalar (i : ℕ) := algebraicNames.mul (algebraicNames.rat (-1)).choose i

private theorem negScalar_comp : Computable negScalar :=
  algebraicNames.mul_comp.comp (.const _) .id

private theorem negScalar_eq (n : ℕ) : algebraicNames.val (negScalar n) = -algebraicNames.val n := by
  have ht : algebraicNames.val (algebraicNames.rat (-1)).choose = -1 := by
    simpa using (algebraicNames.rat (-1)).choose_spec
  rw [negScalar,algebraicNames.mul_spec,ht,neg_one_mul]

private def negPair (a : Isolates.Coeff) := (negScalar a.1,negScalar a.2)

private theorem negPair_eq (a : Isolates.Coeff) : vector (negPair a) = -vector a := by
  funext i
  fin_cases i <;> simp [vector,negPair,negScalar_eq]

private def flipped (e j : ℕ) := negPair (Isolates.atIndex e j.unpair.1 j.unpair.2)

private theorem flipped_comp : Computable₂ flipped := by
  have hp := Isolates.at_pr.comp (Primrec.fst.pair (Primrec.unpair.comp .snd))
  exact ((negScalar_comp.comp (Primrec.fst.comp hp).to_comp).pair
    (negScalar_comp.comp (Primrec.snd.comp hp).to_comp)).to₂

/-- Fill all relevant indices explicitly, so reversing a short input
does not rely on how its missing coefficients are decoded. -/
def negateTable (d e : ℕ) :=
  Encodable.encode ((List.range ((d+1)^2)).map (flipped e))

private theorem makeTable_comp :
    Computable (fun p : ℕ × ℕ => (List.range p.1).map (flipped p.2)) := by
  apply (Computable.nat_rec (h := fun a t => t.2 ++ [flipped a.2 t.1]) .fst (.const [])
    (Primrec.list_append.to_comp.comp (Computable.snd.comp .snd)
      (Primrec.list_cons.to_comp.comp (flipped_comp.comp (Computable.snd.comp .fst)
        (Computable.fst.comp .snd)) (.const [])))).of_eq
  intro a
  generalize a.1 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil]
    rw [ih]

theorem negateTable_comp : Computable₂ negateTable := by
  have hh : Primrec (fun p : ℕ × ℕ => (p.1+1)^2) := by
    simp only [sq]
    exact Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1))
      (Primrec.nat_add.comp .fst (.const 1))
  exact (Primrec.encode.to_comp.comp (makeTable_comp.comp (hh.pair .snd).to_comp)).to₂

theorem tableField_negate (d e : ℕ) : tableField d (negateTable d e) = -tableField d e := by
  funext z
  simp only [tableField,raw,forms,Pi.neg_apply,← sum_neg_distrib]
  refine sum_congr rfl fun n hn => ?_
  refine sum_congr rfl fun i hi => ?_
  have hin := Nat.le_of_lt_succ (mem_range.mp hi)
  have hnd := (mem_Icc.mp hn).2
  have hlt : Nat.pair n i < (d+1)^2 :=
    (Nat.pair_lt_max_add_one_sq n i).trans_le
      (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le hnd (hin.trans hnd))) 2)
  have he : Isolates.atIndex (negateTable d e) n i = negPair (Isolates.atIndex e n i) := by
    simp only [Isolates.atIndex,Isolates.row,negateTable,Encodable.encodek,List.getD_eq_getElem?_getD,
      List.getElem?_map,List.getElem?_range hlt,Option.map_some,Option.getD_some,flipped,
      Nat.unpair_pair]
  simp [polynomialTable,he,negPair_eq]

theorem table_queries (d : ℕ) :
    LocalQuery.Both (fun _ => True) (tableField d) (negateTable d) :=
  Chain.Table.Compiled.queries (table_chain d) (negateTable_comp.comp (.const d) .id)
    (tableField_negate d)

/-- Pairing the degree with the algebraic table gives a single index space. -/
def variableTable (e : ℕ) := tableField e.unpair.1 e.unpair.2

def variableNegate (e : ℕ) :=
  Nat.pair e.unpair.1 (negateTable e.unpair.1 e.unpair.2)

theorem variableNegate_comp : Computable variableNegate := by
  have hd := (Primrec.fst.comp Primrec.unpair).to_comp
  have he := (Primrec.snd.comp Primrec.unpair).to_comp
  exact Primrec₂.natPair.to_comp.comp hd (negateTable_comp.comp hd he)

theorem variableTable_negate (e : ℕ) : variableTable (variableNegate e) = -variableTable e := by
  simp only [variableTable,variableNegate,Nat.unpair_pair,tableField_negate]

theorem variable_compiled : Chain.Table.Compiled variableTable := by
  apply Chain.Table.compiler (d := fun e => e.unpair.1) (C := fun e => polynomialTable e.unpair.2)
    (Primrec.fst.comp Primrec.unpair).to_comp
  intro k
  simp only [polynomialTable,coords.apply_symm_apply]
  have ht : Primrec (fun p : ℕ × ℕ × ℕ => Isolates.atIndex p.1.unpair.2 p.2.1 p.2.2) :=
    Isolates.at_pr.comp ((Primrec.snd.comp (Primrec.unpair.comp .fst)).pair .snd)
  fin_cases k
  · exact Known.code _ (Primrec.fst.comp ht)
  · exact Known.code _ (Primrec.snd.comp ht)

theorem variable_queries :
    LocalQuery.Both (fun _ => True) variableTable variableNegate :=
  variable_compiled.queries variableNegate_comp variableTable_negate

/-- The center corollary on the same fixed-degree algebraic tables. -/
theorem table_noncenter (d : ℕ) :
    ∃ A, REPred A ∧ ∀ i, Monodromic (tableField d i) → (A i ↔ ¬ Center (tableField d i)) := by
  obtain ⟨N⟩ := table_names d
  obtain ⟨A,hA,hh⟩ := N.center
  refine ⟨A,hA,fun i hi => ?_⟩
  have hr : ODE.Realizes (original d (polynomialTable i)) (tableField d i) :=
    LocalFlow.realizes_lip (raw_regular _ _).locallyLipschitz (raw_zero _ _)
  rw [hh i hi,center_realizes hr]

end Plane.AlgebraicSeries
