import Plane.AlgebraicSeriesOracle
import Plane.PoleRaysFlow
import Plane.ProbeEither

/-!
# Exact Taylor programs for polynomial vector fields

The polynomial chart indexes coefficients by degree and exponent of x.
Taylor queries use both exponents. Only the triangular table of degrees
one through d needs to be supplied. The cutoff is d + 1 at every radius.
-/

noncomputable section
namespace Plane.AlgebraicSeries
open Euler Euler.Net Evolution.PolynomialChart Focal.Exact Finset
open Escape (coords)

private def polynomialCoeff (d : ℕ) (C : ℕ → ℕ → ℂ) (p : Index) : Pt :=
  if p.1+p.2 ∈ Icc 1 d then coords (C (p.1+p.2) p.1) else 0

private theorem polynomial_sum (d : ℕ) (C : ℕ → ℕ → ℂ) (x : Pt) :
    HasSum (term (polynomialCoeff d C) x) (pointField (raw d C) x) := by
  let s := (Icc 1 d).sigma (fun n => (univ : Finset (Fin (n+1))))
  let f := term (polynomialCoeff d C) x ∘ pair
  have zero : ∀ p ∉ s, f p = 0 := by
    rintro ⟨n,i⟩ hp
    have hn : n ∉ Icc 1 d := fun h => hp (mem_sigma.mpr ⟨h,mem_univ _⟩)
    simp [f,term,polynomialCoeff,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt),hn]
  have eval : (∑ p ∈ s, f p) = pointField (raw d C) x := by
    unfold s pointField raw
    rw [sum_sigma,map_sum]
    apply sum_congr rfl
    intro n hn
    unfold forms
    rw [map_sum,← Fin.sum_univ_eq_sum_range
      (fun i => coords (((coords.symm x).re ^ i * (coords.symm x).im ^ (n-i)) • C n i))]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul]
    simp [f,term,polynomialCoeff,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt),hn]
  rw [← eval,← pair.hasSum_iff]
  exact hasSum_sum_of_ne_finset_zero zero

private theorem polynomial_tail (d : ℕ) (C : ℕ → ℕ → ℂ) (R k : ℕ) :
    Series.AbsoluteTail (polynomialCoeff d C) R k (d+1) := by
  intro s hs
  rw [sum_eq_zero]
  · positivity
  intro p hp
  have hn : p.1+p.2 ∉ Icc 1 d :=
    fun h => Nat.not_succ_le_self d ((hs p hp).trans (mem_Icc.mp h).2)
  simp [polynomialCoeff,hn]

private def polynomialGraph (d z : ℕ) (g : Isolates.Graph) : Isolates.Graph :=
  fun e i j a => ((1 ≤ i+j ∧ i+j ≤ d) ∧ g e (i+j) i a) ∨
    (¬(1 ≤ i+j ∧ i+j ≤ d) ∧ a = (z,z))

private theorem polynomialGraph_aux {α : Type} [Primcodable α] (d z : ℕ)
    {g : Isolates.Graph} (hg : Isolates.Enumerable g)
    {e n i : α → ℕ} {a : α → Isolates.Coeff}
    (he : Primrec e) (hn : Primrec n) (hi : Primrec i) (ha : Primrec a) :
    REPred (fun p => ((1 ≤ n p ∧ n p ≤ d) ∧ g (e p) (n p) (i p) (a p)) ∨
      (¬(1 ≤ n p ∧ n p ≤ d) ∧ a p = (z,z))) := by
  have hr := (Primrec.nat_le.comp (.const 1) hn).and (Primrec.nat_le.comp hn (.const d))
  unfold Isolates.Enumerable at hg
  exact either (both hr.computablePred.to_re (pre hg (he.pair (hn.pair (hi.pair ha)))))
    (hr.not.and (Primrec.eq.comp ha (.const (z,z)))).computablePred.to_re

private theorem polynomialGraph_re (d z : ℕ) {g : Isolates.Graph} (hg : Isolates.Enumerable g) :
    Isolates.Enumerable (polynomialGraph d z g) := by
  have hi : Primrec (fun p : ℕ × ℕ × ℕ × Isolates.Coeff => p.2.1) :=
    Primrec.fst.comp .snd
  have hn := Primrec.nat_add.comp hi (Primrec.fst.comp (Primrec.snd.comp .snd))
  have ha := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ × Isolates.Coeff)))
  exact polynomialGraph_aux d z hg .fst hn hi ha

private def polynomialProgram (d z : ℕ) {g : Isolates.Graph} (hg : Isolates.Enumerable g) :
    Program where
  coeff := polynomialGraph d z g
  cutoff _ _ _ N := N = d+1
  coeff_re := polynomialGraph_re d z hg
  cutoff_re := (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
    (.const (d+1))).computablePred.to_re

theorem polynomial (d : ℕ) {g : Isolates.Graph} (hg : Isolates.Enumerable g) :
    ∃ P : Program, ∀ (e : ℕ) (C : ℕ → ℕ → ℂ),
      (∀ n ∈ Icc 1 d, ∀ i ≤ n, (∃ a, g e n i a) ∧
        ∀ a, g e n i a → vector a = coords (C n i)) →
      Name P e (pointField (raw d C)) := by
  obtain ⟨z,hz⟩ := algebraicNames.rat 0
  have hzero : vector (z,z) = 0 := by
    funext i
    fin_cases i <;> simp [vector,hz]
  refine ⟨polynomialProgram d z hg,fun e C h => ⟨polynomialCoeff d C,?_⟩⟩
  refine ⟨⟨?_,?_⟩,?_,polynomial_sum d C,fun _ _ _ => ⟨d+1,rfl⟩,?_⟩
  · intro i j
    by_cases hn : i+j ∈ Icc 1 d
    · obtain ⟨a,ha⟩ := (h _ hn i (Nat.le_add_right ..)).1
      exact ⟨a,Or.inl ⟨mem_Icc.mp hn,ha⟩⟩
    exact ⟨(z,z),Or.inr ⟨fun h => hn (mem_Icc.mpr h),rfl⟩⟩
  · intro i j a ha
    rcases ha with ⟨hn,ha⟩|⟨hn,rfl⟩
    · simpa [polynomialCoeff,hn] using (h _ (mem_Icc.mpr hn) i (Nat.le_add_right ..)).2 _ ha
    · simpa [polynomialCoeff,hn] using hzero
  · simp [pointField,raw_zero]
  · intro R k _ N hN
    change N = d+1 at hN
    rw [hN]
    exact polynomial_tail d C R k

def polynomialTable (e n i : ℕ) := coords.symm (vector (Isolates.atIndex e n i))

theorem polynomial_table (d : ℕ) :
    ∃ P : Program, ∀ e, Name P e (pointField (raw d (polynomialTable e))) := by
  let g : Isolates.Graph := fun e n i a => Isolates.atIndex e n i = a
  have hg : Isolates.Enumerable g := by
    have hi : Primrec (fun p : ℕ × ℕ × ℕ × Isolates.Coeff => p.2.1) :=
      Primrec.fst.comp .snd
    have hn := Primrec.fst.comp (Primrec.snd.comp
      (Primrec.snd (α := ℕ) (β := ℕ × ℕ × Isolates.Coeff)))
    exact (Primrec.eq.comp (Isolates.at_pr.comp (.pair .fst (hi.pair hn)))
      (Primrec.snd.comp (Primrec.snd.comp .snd))).computablePred.to_re
  obtain ⟨P,hP⟩ := polynomial d hg
  refine ⟨P,fun e => hP e _ ?_⟩
  intro n _ i _
  refine ⟨⟨_,rfl⟩,?_⟩
  intro a ha
  rw [← show Isolates.atIndex e n i = a from ha]
  simp [polynomialTable]

/-- The indices cover exactly the polynomial fields with zero constant term
and real algebraic coordinates in each monomial. -/
theorem polynomial_table_iff (d : ℕ) (F : ℂ → ℂ) :
    (∃ e, raw d (polynomialTable e) = F) ↔
    ∃ C : ℕ → ℕ → ℂ, raw d C = F ∧ ∀ n ∈ Icc 1 d, ∀ i ≤ n,
      IsAlgebraic ℚ (C n i).re ∧ IsAlgebraic ℚ (C n i).im := by
  constructor
  · rintro ⟨e,rfl⟩
    refine ⟨_,rfl,fun n _ i _ => ?_⟩
    exact ⟨(algebraic_range _).mp ⟨(Isolates.atIndex e n i).1,rfl⟩,
      (algebraic_range _).mp ⟨(Isolates.atIndex e n i).2,rfl⟩⟩
  rintro ⟨C,rfl,h⟩
  have data (n i : ℕ) : ∃ a : Isolates.Coeff,
      n ∈ Icc 1 d → i ≤ n → vector a = coords (C n i) := by
    by_cases hh : n ∈ Icc 1 d ∧ i ≤ n
    · obtain ⟨u,hu⟩ := (algebraic_range _).mpr (h n hh.1 i hh.2).1
      obtain ⟨v,hv⟩ := (algebraic_range _).mpr (h n hh.1 i hh.2).2
      refine ⟨(u,v),fun _ _ => ?_⟩
      funext j
      fin_cases j <;> simp [vector,hu,hv]
    exact ⟨(0,0),fun hn hi => (hh ⟨hn,hi⟩).elim⟩
  choose q hq using data
  let t : List Isolates.Coeff := List.ofFn fun j : Fin ((d+1)^2) =>
    q j.val.unpair.1 j.val.unpair.2
  refine ⟨Encodable.encode t,?_⟩
  funext z
  refine sum_congr rfl fun n hn => ?_
  refine sum_congr rfl fun i hi => ?_
  have hin := Nat.le_of_lt_succ (mem_range.mp hi)
  have hnd := (mem_Icc.mp hn).2
  have hlt : Nat.pair n i < (d+1)^2 :=
    (Nat.pair_lt_max_add_one_sq n i).trans_le
      (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le hnd (hin.trans hnd))) 2)
  have he : Isolates.atIndex (Encodable.encode t) n i = q n i := by
    simp only [Isolates.atIndex,Isolates.row,Encodable.encodek,t,List.getD_eq_getElem?_getD,
      List.getElem?_ofFn,dite_eq_left hlt,Option.getD_some,Nat.unpair_pair]
  simp [polynomialTable,he,hq n i hn hin]

end Plane.AlgebraicSeries
