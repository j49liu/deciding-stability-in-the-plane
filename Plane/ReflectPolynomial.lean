import Plane.PoleRaysUniversal
import Plane.RotationDefs

/-! # Reflected time reversal on finite rational coefficient tables

For the monomial indexed by total degree j and x exponent i, reflection
contributes the sign of (-1)^(j-i). Reversing time and conjugating the
output therefore negates exactly one of the two coefficient coordinates.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart
open Finset
open scoped ComplexConjugate

def reflectedPair {α : Type} (neg : α → α) (m : ℕ) (v : α × α) :=
  if m % 2 = 0 then (neg v.1,v.2) else (v.1,neg v.2)

theorem reflectedPair_value {α : Type} (neg : α → α) (val : α → ℝ)
    (hn : ∀ a, val (neg a) = -val a) (m : ℕ) (v : α × α) :
    let u := reflectedPair neg m v
    (⟨val u.1,val u.2⟩ : ℂ) = ((-1 : ℝ)^m) • (-conj (⟨val v.1,val v.2⟩ : ℂ)) := by
  dsimp only
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one m with h|h <;>
    apply Complex.ext <;> simp [reflectedPair,h,hn]

theorem raw_reflect {d : ℕ} {A B : ℕ → ℕ → ℂ}
    (h : ∀ j ∈ Icc 1 d, ∀ i ≤ j, B j i = ((-1 : ℝ)^(j-i)) • (-conj (A j i))) :
    raw d B = Plane.Return.Rotation.reflect (raw d A) := by
  funext z
  simp only [raw,Plane.Return.Rotation.reflect,forms,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [h j hj i (Nat.le_of_lt_succ (mem_range.mp hi)),Complex.conj_re,Complex.conj_im,
    ← Complex.conjCLE_apply ((z.re ^ i * (-z.im) ^ (j-i)) • A j i),map_smul,
    Complex.conjCLE_apply,smul_smul,smul_neg,neg_pow]
  ring_nf

namespace Rational
open Scalar.Numeric Plane.Euler

def reflectAt (e k : ℕ) :=
  reflectedPair negQ (k.unpair.1-k.unpair.2) ((read e).2.getD k blank)

def reflectCode (e : ℕ) :=
  Encodable.encode (degree e,(List.range (read e).2.length).map (reflectAt e))

theorem reflectAt_pr : Primrec₂ reflectAt := by
  have h := Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have hm := Primrec.nat_sub.comp (Primrec.fst.comp h) (Primrec.snd.comp h)
  have hv := (Primrec.list_getD blank).comp (Primrec.snd.comp (read_pr.comp .fst))
    (Primrec.snd (α := ℕ) (β := ℕ))
  have h₁ := Primrec.fst.comp hv
  have h₂ := Primrec.snd.comp hv
  exact (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hm (.const 2)) (.const 0))
    ((negQ_pr.comp h₁).pair h₂) (h₁.pair (negQ_pr.comp h₂))).to₂

theorem reflectCode_pr : Primrec reflectCode :=
  Primrec.encode.comp (codes.degree_pr.pair
    (Primrec.list_map (Primrec.list_range.comp
      (Primrec.list_length.comp (Primrec.snd.comp read_pr))) reflectAt_pr))

theorem degree_reflectCode (e : ℕ) : degree (reflectCode e) = degree e := by
  simp only [degree,reflectCode,read_encode]

theorem coeff_reflectCode (e j i : ℕ) :
    coeff (reflectCode e) j i = ((-1 : ℝ)^(j-i)) • (-conj (coeff e j i)) := by
  have hh : ((List.range (read e).2.length).map (reflectAt e)).getD (Nat.pair j i) blank =
      reflectedPair negQ (j-i) ((read e).2.getD (Nat.pair j i) blank) := by
    by_cases h : Nat.pair j i < (read e).2.length
    · rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range h]
      simp only [Option.map_some,Option.getD_some,reflectAt,Nat.unpair_pair]
    rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt h),
      List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
    unfold reflectedPair
    split <;> rfl
  rw [coeff_spec,coeff_spec]
  simp only [reflectCode,read_encode,hh]
  exact reflectedPair_value negQ val neg_val _ _

theorem polynomial_reflectCode (e : ℕ) :
    polynomial (reflectCode e) = Plane.Return.Rotation.reflect (polynomial e) := by
  rw [polynomial,degree_reflectCode]
  exact raw_reflect (fun j _ i _ => coeff_reflectCode e j i)

end Rational
end Plane.Evolution.PolynomialChart
