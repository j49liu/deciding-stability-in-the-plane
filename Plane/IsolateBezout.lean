import Mathlib

/-!
# Moving a polynomial level away from critical values

The critical polynomial includes both endpoints of the unit interval.
The level is shifted by a natural multiple of a nonzero parameter.
A polynomial Bézout certificate excludes changes of sign along the level.
-/
noncomputable section
namespace Plane.Isolates.Level
open Polynomial Set

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]

def critical (p : R[X]) := X * (1-X) * derivative p
def moved (p : R[X]) (a : R) (k : ℕ) := p - C ((k+2:ℕ) * a)

omit [IsDomain R] [CharZero R] in
lemma critical_moved (p : R[X]) (a : R) (k : ℕ) :
    critical (moved p a k) = critical p := by simp [critical,moved]

lemma shift_injective {a : R} (ha : a ≠ 0) :
    Function.Injective (fun k : ℕ => ((k+2:ℕ) : R) * a) := by
  intro i j he
  have h : i + 2 = j + 2 := Nat.cast_injective (mul_right_cancel₀ ha he)
  omega

private theorem generic (p q : R[X]) (hq : q ≠ 0) {a : R} (ha : a ≠ 0) :
    ∃ k, (moved p a k).resultant q ≠ 0 := by
  let L := FractionRing R
  let K := AlgebraicClosure L
  let ι := algebraMap R L
  have hi : Function.Injective ι := IsFractionRing.injective R L
  let φ (k : ℕ) := algebraMap L K (ι (((k+2:ℕ):R) * a))
  have hin : Function.Injective φ := (algebraMap L K).injective.comp (hi.comp (shift_injective ha))
  let S := (fun z : K => aeval z (p.map ι)) '' (q.map ι).rootSet K
  have hs : S.Finite := ((q.map ι).rootSet_finite K).image _
  obtain ⟨k,hk⟩ := (hs.preimage hin.injOn).exists_notMem
  have hc : IsCoprime ((moved p a k).map ι) (q.map ι) := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed L K]
    intro z
    by_cases he : aeval z (q.map ι) = 0
    · left
      intro hz
      have hz' : aeval z (p.map ι) = φ k := by
        rw [moved,Polynomial.map_sub,map_C,_root_.map_sub,aeval_C] at hz
        exact sub_eq_zero.mp hz
      exact hk ⟨z,mem_rootSet.mpr ⟨(Polynomial.map_ne_zero_iff hi).mpr hq,he⟩,hz'⟩
    · exact .inr he
  refine ⟨k,fun he => resultant_ne_zero _ _ hc ?_⟩
  rw [natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,
    resultant_map_map,he,_root_.map_zero]

theorem certificate (p : R[X]) {a : R} (ha : a ≠ 0) :
    ∃ (k : ℕ) (A B : R[X]) (Q : R), Q ≠ 0 ∧
      moved p a k * A + critical (moved p a k) * B = C Q := by
  by_cases hd : derivative p = 0
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, p.coeff 0 ≠ (k+2:ℕ) * a := by
      by_contra! h
      exact zero_ne_one (shift_injective ha ((h 0).symm.trans (h 1)))
    refine ⟨k,1,0,_,sub_ne_zero.mpr hk,?_⟩
    rw [mul_one,mul_zero,add_zero,moved,_root_.map_sub]
    congr 1
    exact eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hd)
  have hn : critical p ≠ 0 := by
    apply mul_ne_zero _ hd
    apply mul_ne_zero X_ne_zero
    exact sub_ne_zero.mpr (fun he => by
      have hh := congrArg (eval (0:R)) he
      simp at hh)
  obtain ⟨k,hk⟩ := generic p (critical p) hn ha
  have ht : (moved p a k).natDegree ≠ 0 := by
    rw [ne_eq,← derivative_eq_zero]
    simpa [moved] using hd
  obtain ⟨A,B,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant (moved p a k) (critical p)
    le_rfl le_rfl (.inl ht)
  exact ⟨k,A,B,_,hk,by rwa [critical_moved]⟩

end Plane.Isolates.Level
