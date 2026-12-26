import Plane.IsolateEffective

/-!
# Squarefree projection onto the radial parameter

A nonzero bivariate polynomial admits a squarefree replacement with
the same zeros. Clearing denominators preserves squarefreeness on
passing to the field of rational functions.
-/
noncomputable section
namespace Plane.Isolates.Level.Project
open Polynomial

variable {R : Type} [CommRing R] [IsDomain R]

private theorem clear (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] (p : L[X]) :
    ∃ a : R, a ≠ 0 ∧ ∃ P : R[X], P.map (algebraMap R L) = C (algebraMap R L a) * p := by
  obtain ⟨a,ha,hp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  refine ⟨a,nonZeroDivisors.ne_zero ha,_,hp.trans ?_⟩
  rw [Algebra.smul_def]
  rfl

theorem squarefree [UniqueFactorizationMonoid R] (L : Type) [Field L] [Algebra R L]
    [IsFractionRing R L] {q : R[X]} (hs : Squarefree q) :
    Squarefree (q.map (algebraMap R L)) := by
  let f := algebraMap R L
  have hf := IsFractionRing.injective R L
  rintro d ⟨p,he⟩
  obtain ⟨a,ha,D,hD⟩ := clear (R := R) L d
  obtain ⟨b,hb,P,hP⟩ := clear (R := R) L p
  have hd : D * D ∣ q * C (a*a*b) := by
    refine ⟨P,Polynomial.map_injective f hf ?_⟩
    simp only [f,Polynomial.map_mul,map_C,he,hD,hP,_root_.map_mul]
    ring
  have hv := Polynomial.map_dvd f (hs.dvd_of_squarefree_of_mul_dvd_mul_right hd)
  rw [map_C,show D.map f = _ from hD] at hv
  have hn : f (a*a*b) ≠ 0 := (map_ne_zero_iff f hf).mpr (mul_ne_zero (mul_ne_zero ha ha) hb)
  exact isUnit_of_dvd_unit ((dvd_mul_left _ _).trans hv) (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn))


variable [UniqueFactorizationMonoid R]

private theorem edges {L : Type} [Field L] [CharZero L] {p : L[X]}
    (hs : Squarefree p) (h₀ : IsCoprime p X) (h₁ : IsCoprime p (1-X)) :
    IsCoprime p (critical p) := by
  have hd : p.Separable := PerfectField.separable_iff_squarefree.mpr hs
  exact (h₀.mul_right h₁).mul_right hd

theorem eliminate (L : Type) [Field L] [CharZero L] [Algebra R L] [IsFractionRing R L] {q : R[X]} (hs : Squarefree q) (h₀ : q.eval 0 ≠ 0)
    (h₁ : q.eval 1 ≠ 0) :
    ∃ (A B : R[X]) (z : R), z ≠ 0 ∧ q * A + critical q * B = C z := by
  by_cases hq : q.natDegree = 0
  · refine ⟨1,0,_,h₀,?_⟩
    rw [mul_one,mul_zero,add_zero,eq_C_of_natDegree_eq_zero hq,eval_C]
  let f := algebraMap R L
  have hf : Function.Injective f := IsFractionRing.injective R L
  have edge (a : R) (ha : q.eval a ≠ 0) : IsCoprime (q.map f) (X - C (f a)) := by
    refine ((irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_).symm
    rintro ⟨d,hd⟩
    apply (map_ne_zero_iff f hf).mpr ha
    rw [← eval_map_apply,hd,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]
  have hc : IsCoprime (q.map f) ((critical q).map f) := by
    have hX : IsCoprime (q.map f) X := by simpa using edge 0 h₀
    have hY : IsCoprime (q.map f) (1-X) := by simpa using (edge 1 h₁).neg_right
    rw [critical,Polynomial.map_mul,Polynomial.map_mul,map_X,Polynomial.map_sub,
      Polynomial.map_one,map_X,← derivative_map]
    have hw := edges (squarefree L hs) hX hY
    unfold critical at hw
    exact hw
  have hr : q.resultant (critical q) ≠ 0 := by
    intro he
    apply resultant_ne_zero _ _ hc
    rw [natDegree_map_eq_of_injective hf,natDegree_map_eq_of_injective hf,
      resultant_map_map,he,_root_.map_zero]
  obtain ⟨A,B,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant q (critical q) le_rfl le_rfl (.inl hq)
  exact ⟨A,B,_,hr,he⟩

end Plane.Isolates.Level.Project
