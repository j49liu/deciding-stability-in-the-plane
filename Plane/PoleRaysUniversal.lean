import Plane.PoleRaysPrograms
import Plane.PoleRaysDecision

/-!
# Rational binary forms of arbitrary degree

A code consists of a degree and a finite table of rational coefficient
pairs. The table index pairs the total degree with the exponent of x.
Every rational binary form with zero constant term has such a code.
Negation acts entry by entry. The only computational hypothesis in the
final result is the decision procedure for the local class.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart.Rational
open Scalar.Numeric Plane.Euler Plane.Search

abbrev Table := ℕ × List Net.Code
def blank : Net.Code := (natQ 0,natQ 0)
def read (e : ℕ) := (Encodable.decode (α := Table) e).getD (0,[])
def degree (e : ℕ) := (read e).1
def index (e j i : ℕ) := Encodable.encode ((read e).2.getD (Nat.pair j i) blank)

theorem read_pr : Primrec read := Primrec.option_getD.comp .decode (.const _)
@[simp] theorem read_encode (p : Table) : read (Encodable.encode p) = p := by
  rw [read,Encodable.encodek]
  rfl

def codes : Disk.Syntax where
  degree := degree
  index := index
  degree_pr := Primrec.fst.comp read_pr
  index_pr := by
    have h : Primrec (fun z : ℕ × ℕ × ℕ => Nat.pair z.2.1 z.2.2) :=
      Primrec.encode.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ))
    exact Primrec.encode.comp ((Primrec.list_getD blank).comp
      (Primrec.snd.comp (read_pr.comp .fst)) h)

def coeff := codes.coeff
def polynomial (e : ℕ) := raw (degree e) (coeff e)

theorem coeff_spec (e j i : ℕ) :
    coeff e j i = let v := (read e).2.getD (Nat.pair j i) blank
                  (⟨val v.1,val v.2⟩:ℂ) := by
  apply Complex.ext <;> simp only [coeff,Disk.Syntax.coeff,codes,index,
    Disk.point_re,Disk.point_im,Net.unpack_encode]

def negatePair (v : Net.Code) := (negQ v.1,negQ v.2)
def negate (e : ℕ) := Encodable.encode (degree e,(read e).2.map negatePair)

theorem negate_pr : Primrec negate :=
  Primrec.encode.comp (codes.degree_pr.pair (Primrec.list_map
    (Primrec.snd.comp read_pr) (g := fun _ => negatePair)
    (((negQ_pr.comp .fst).pair (negQ_pr.comp .snd)).comp .snd).to₂))

theorem degree_negate (e : ℕ) : degree (negate e) = degree e := by
  simp only [degree,negate,read_encode]

theorem coeff_negate (e j i : ℕ) : coeff (negate e) j i = -coeff e j i := by
  have h : ((read e).2.map negatePair).getD (Nat.pair j i) blank =
      negatePair ((read e).2.getD (Nat.pair j i) blank) :=
    List.getD_map _ blank negatePair
  rw [coeff_spec,coeff_spec]
  simp only [negate,read_encode,h,negatePair,neg_val]
  rfl

theorem polynomial_negate (e : ℕ) : polynomial (negate e) = -polynomial e := by
  funext z
  simp only [polynomial,raw,forms,degree_negate,coeff_negate,smul_neg,
    Finset.sum_neg_distrib,Pi.neg_apply]

def codeQ (q : ℚ) : QCode := (q.num.toNat,(-q.num).toNat,q.den-1)

@[simp] theorem val_codeQ (q : ℚ) : val (codeQ q) = q := by
  have h := congrArg (fun n : ℤ => (n : ℝ)) (Int.toNat_sub_toNat_neg q.num)
  simp only [Int.cast_sub,Int.cast_natCast] at h
  rw [codeQ,val,Rat.cast_def,Nat.cast_pred q.den_pos,sub_add_cancel,h]

theorem covers (d : ℕ) (u v : ℕ → ℕ → ℚ) :
    ∃ e, degree e = d ∧
      polynomial e = raw d (fun j i => (⟨u j i,v j i⟩:ℂ)) := by
  let atIndex (k : Fin ((d+1)^2)) :=
    (codeQ (u k.val.unpair.1 k.val.unpair.2),codeQ (v k.val.unpair.1 k.val.unpair.2))
  let l := List.ofFn atIndex
  let e := Encodable.encode (d,l)
  have he : degree e = d := by simp only [e,degree,read_encode]
  refine ⟨e,he,?_⟩
  funext z
  rw [polynomial,he,raw,raw]
  apply Finset.sum_congr rfl
  intro j hj
  unfold forms
  apply Finset.sum_congr rfl
  intro i hi
  have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hji := (Finset.mem_Icc.mp hj).2
  have hl : Nat.pair j i < l.length := by
    rw [show l.length = (d+1)^2 by simp [l]]
    exact (Nat.pair_lt_max_add_one_sq _ _).trans_le
      (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le hji (hij.trans hji))) _)
  have hv : l.getD (Nat.pair j i) blank = (codeQ (u j i),codeQ (v j i)) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]
    simp [l,atIndex]
  simp only [coeff_spec,e,read_encode,hv,val_codeQ]

def admissible (e : ℕ) := Class (degree e) (coeff e)
def gas (e : ℕ) := (original (degree e) (coeff e)).GAS
def periodic (e : ℕ) := HasPeriod (degree e) (coeff e)
def restricted (e : ℕ) := admissible e ∧ periodic e

theorem entry_re :
    REPred (fun e => ∃ n : ℕ, (forward (degree e) (coeff e)).Enters 1 1 (n+1)) :=
  codes.entry_re

def family (h : ComputablePred admissible) : Family where
  degree := degree
  coeff := coeff
  neg := negate
  neg_computable := negate_pr.to_comp
  neg_degree := degree_negate
  neg_field := polynomial_negate
  test := h
  entry := entry_re

theorem classification (h : ComputablePred admissible) :
    DecidesOn (fun e => ¬ periodic e) gas ∧
    Relative gas restricted ∧ Relative restricted gas ∧
    ∃ P, REPred P ∧ ∀ i, ¬ gas i ↔ P i ∨ periodic i :=
  (family h).classification

end Plane.Evolution.PolynomialChart.Rational
