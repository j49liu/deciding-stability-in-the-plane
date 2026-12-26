import Plane.AdaptDefs
import Plane.FoliateDecision

/-! # Excluding positive rational resonance on the first jet -/

noncomputable section
namespace Plane.Foliate
open BlowupJet Euler AlgebraicSeries
open Focal.Exact (algebraicNames Known)
open Isolates (Graph Coeff)
open Resolve (Jet)
open Eigen (Input)

/-- Total division covers vanishing diagonal entries. Neither a single
zero nor two zero entries can give a nonzero common scale. -/
theorem resonant_iff (A : Jet) :
    Resonant A ↔ Eigen.PositiveRational (A (1,0) 0 / A (0,1) 1) := by
  constructor
  · rintro ⟨p,q,t,hp,hq,ht,hx,hy⟩
    rw [hx,hy]
    exact ⟨(p:ℚ)/q,by positivity,by simp [mul_div_mul_right _ _ ht]⟩
  · rintro ⟨r,hr,he⟩
    have hu : 0 < A (1,0) 0 / A (0,1) 1 := by rw [he]; exact_mod_cast hr
    have hy : A (0,1) 1 ≠ 0 := by
      intro h
      simp [h] at hu
    have hp : (r.num.toNat : ℝ) = r.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr.le)
    have hq : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    rw [Rat.cast_def,← hp] at he
    refine ⟨r.num.toNat,r.den,A (0,1) 1/r.den,?_,r.den_pos,div_ne_zero hy hq,?_,?_⟩
    · by_contra! h
      rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_div] at he
      exact hu.ne' he
    · rw [(div_eq_iff hy).mp he]
      ring
    · exact (mul_div_cancel₀ _ hq).symm

namespace Decision

variable {g : Graph}

private def diagonalRead (g : Graph) (P : ℝ → ℝ → Prop) (p : Input) :=
  ∃ v w, g p.2.2.2 1 0 v ∧ g p.2.2.2 0 1 w ∧ P (vector v 0) (vector w 1)

private theorem diagonalRead_iff {p : Input} {A : Jet} (he : Coefficients g p.2.2.2 A)
    (P : ℝ → ℝ → Prop) : diagonalRead g P p ↔ P (A (1,0) 0) (A (0,1) 1) := by
  constructor
  · rintro ⟨v,w,hv,hw,hp⟩
    rwa [← he.exactCoeff _ _ _ hv,← he.exactCoeff _ _ _ hw]
  · intro hp
    obtain ⟨v,hv⟩ := he.get 1 0
    obtain ⟨w,hw⟩ := he.get 0 1
    refine ⟨v,w,hv,hw,?_⟩
    rwa [he.exactCoeff _ _ _ hv,he.exactCoeff _ _ _ hw]

private theorem diagonalRead_re (hg : Isolates.Enumerable g) {P : ℝ → ℝ → Prop}
    (hp : Eigen.Test P) : REPred (diagonalRead g P) := by
  unfold diagonalRead Isolates.Enumerable at *
  apply enum_exists
  apply enum_exists
  have hx := Primrec.fst (α := Input × Coeff) (β := Coeff)
  have he := index.comp (Primrec.fst.comp hx)
  have hv := Primrec.snd.comp hx
  have hw := Primrec.snd (α := Input × Coeff) (β := Coeff)
  apply both (Euler.pre hg (he.pair ((Primrec.const 1).pair ((Primrec.const 0).pair hv))))
  apply both (Euler.pre hg (he.pair ((Primrec.const 0).pair ((Primrec.const 1).pair hw))))
  exact (hp _ (Known.code algebraicNames (Primrec.fst.comp hv))
    (Known.code algebraicNames (Primrec.snd.comp hw))).1

theorem nonresonant (hg : Isolates.Enumerable g) : Answers g (fun _ A => ¬ Resonant A) := by
  have ht := Eigen.Test.ratioPos.and Eigen.Test.ratioRat
  refine ⟨_,_,diagonalRead_re hg ht.not,diagonalRead_re hg ht,?_⟩
  intro p A he
  simp only [diagonalRead_iff he,resonant_iff,Eigen.posRat_iff,not_not,and_self]

end Decision

/-- Decide the strengthened stopping condition from the two flags and
the constant and linear coefficients, without an expansion witness. -/
theorem adapted_decision {g : Graph} (hg : Isolates.Enumerable g) :
    ∃ Y N : Input → Prop, REPred Y ∧ REPred N ∧
      ∀ {e A}, Coefficients g e A →
        ∀ (b x y : Bool), (x = true ↔ Inv A false) → (b = true → (y = true ↔ Inv A true)) →
          (Y (b,x,y,e) ↔ Adapted A b) ∧ (N (b,x,y,e) ↔ ¬ Adapted A b) := by
  obtain ⟨Y,N,hy,hn,h⟩ := terminal_decision hg
  obtain ⟨U,V,hu,hv,k⟩ := (Decision.regular hg).or (Decision.nonresonant hg)
  refine ⟨_,_,both hy hu,either hn hv,?_⟩
  intro e A he b x y hx hy'
  have ht := h he b x y hx hy'
  have hs := k (b,x,y,e) he
  have hm : A (0,0) ≠ 0 ∨ ¬ Resonant A ↔ (A (0,0) = 0 → ¬ Resonant A) := by
    exact imp_iff_not_or.symm
  exact ⟨and_congr ht.1 (hs.1.trans hm),
    (or_congr ht.2 (hs.2.trans (not_congr hm))).trans not_and_or.symm⟩

end Plane.Foliate
