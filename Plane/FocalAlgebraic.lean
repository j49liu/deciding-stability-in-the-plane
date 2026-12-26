import Plane.FocalAlgebraicTests

/-! # Effective arithmetic of all real algebraic numbers

The input code is a sparse rational polynomial, two rational endpoints
and a natural shift. Invalid lists name zero. Arithmetic searches for
a new name and a common primitive-element certificate. Completeness
of the certificate search is proved for all inputs.
-/
noncomputable section
namespace Plane.Focal.Alg
open _root_.Scalar.Numeric Denumerable Encodable

/-- The polynomial X−1 with endpoints 1/2,2 and shift 1. -/
def fallback : Label :=
  ([(1,natQ 1),(0,negQ (natQ 1))],invQ (natQ 2),natQ 2,1)

theorem fallback_good : Good fallback := by
  norm_num [Good,fallback,left,right,low,der]

theorem fallback_zero : real fallback = 0 := by
  have hu : root fallback = 1 := (fallback_good.unique
    (x := 1) (by norm_num [left,right,fallback]) (by norm_num [fallback])).symm
  rw [real,hu]
  norm_num [shift,fallback]

open Classical in
def label (n : ℕ) : Label :=
  if Good (ofNat Label n) then ofNat Label n else fallback

theorem label_pr : Primrec label := by
  classical
  exact Primrec.ite (good_pr (Primrec.ofNat Label)) (Primrec.ofNat Label) (.const _)

theorem label_good (n : ℕ) : Good (label n) := by
  unfold label
  split
  · assumption
  · exact fallback_good

theorem label_enc {a : Label} (ha : Good a) : label (encode a) = a := by
  rw [label,ofNat_encode,ite_eq_left ha]

def number (n : ℕ) := real (label n)

theorem integral (n : ℕ) : IsIntegral ℚ (number n) :=
  (label_good n).integral.sub (isIntegral_natCast _)

theorem number_surj {x : ℝ} (h : IsIntegral ℚ x) : ∃ n, number n = x := by
  obtain ⟨a,ha,hx⟩ := represent h
  exact ⟨encode a,by rw [number,label_enc ha,hx]⟩

def attempt (mul : Bool) (p : ℕ × ℕ) (n : ℕ) :=
  Verifies mul (label p.1) (label p.2)
    (label (ofNat (ℕ × Check) n).1) (ofNat (ℕ × Check) n).2

theorem attempt_pr (mul : Bool) : PrimrecRel (attempt mul) := by
  let g := Primrec.ofNat (ℕ × Check)
  exact verifies_pr mul (label_pr.comp (Primrec.fst.comp .fst))
    (label_pr.comp (Primrec.snd.comp .fst))
    (label_pr.comp (Primrec.fst.comp (g.comp .snd))) (Primrec.snd.comp (g.comp .snd))

theorem attempt_exists (mul : Bool) (p : ℕ × ℕ) : ∃ n, attempt mul p n := by
  have hi : IsIntegral ℚ (op mul (number p.1) (number p.2)) := by
    cases mul
    · exact (integral p.1).add (integral p.2)
    · exact (integral p.1).mul (integral p.2)
  obtain ⟨n,hn⟩ := number_surj hi
  obtain ⟨w,hw⟩ := (verifies_iff (mul := mul) (label_good p.1)
    (label_good p.2) (label_good n)).mpr hn.symm
  exact ⟨encode (n,w),by rw [attempt,ofNat_encode]; exact hw⟩

theorem arithmetic (mul : Bool) :
    ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧
      ∀ i j, number (f i j) = op mul (number i) (number j) := by
  classical
  let P (p : ℕ × ℕ) : ℕ →. Bool := fun n => Part.some (decide (attempt mul p n))
  have hr : Partrec (fun p => Nat.rfind (P p)) :=
    Partrec.rfind (attempt_pr mul).computablePred.decide.partrec
  have hd (p : ℕ × ℕ) : (Nat.rfind (P p)).Dom := by
    rw [Nat.rfind_dom]
    simpa [P] using attempt_exists mul p
  let k (p : ℕ × ℕ) := (Nat.rfind (P p)).get (hd p)
  have hk : Computable k := hr.of_eq_tot (fun p => Part.get_mem _)
  refine ⟨fun i j => (ofNat (ℕ × Check) (k (i,j))).1,
    Computable.fst.comp ((Primrec.ofNat (ℕ × Check)).to_comp.comp hk),fun i j => ?_⟩
  have he : attempt mul (i,j) (k (i,j)) := by
    simpa [P,k] using Nat.rfind_spec (Part.get_mem (hd (i,j)))
  exact ((verifies_iff (mul := mul) (label_good i) (label_good j)
    (label_good _)).mp ⟨_,he⟩).symm

theorem equality : REPred (fun p : ℕ × ℕ => number p.1 = number p.2) := by
  let T (p : ℕ × ℕ) (w : Check) :=
    Verifies false (label p.1) (label (encode fallback)) (label p.2) w
  have hp : PrimrecRel T := verifies_pr false (label_pr.comp (Primrec.fst.comp .fst))
    (.const _) (label_pr.comp (Primrec.snd.comp .fst)) .snd
  apply (Euler.enum_exists (P := T) (PrimrecPred.computablePred hp).to_re).of_eq
  intro p
  have hh := verifies_iff (mul := false) (label_good p.1) (label_good (encode fallback))
    (label_good p.2)
  simpa [T,op,number,label_enc fallback_good,fallback_zero] using hh

end Plane.Focal.Alg

namespace Plane.Focal.Exact
open Alg

/-- Exact arithmetic with a total representation of the real algebraic numbers. -/
def algebraicNames : Exact where
  val := number
  rat q := number_surj (by
    simpa using (isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := q)))
  add := (arithmetic false).choose
  mul := (arithmetic true).choose
  add_comp := (arithmetic false).choose_spec.1
  mul_comp := (arithmetic true).choose_spec.1
  add_spec := (arithmetic false).choose_spec.2
  mul_spec := (arithmetic true).choose_spec.2
  eq_re := equality
  neg_re := (negative_pr label_pr label_good).computablePred.to_re
  pos_re := (positive_pr label_pr label_good).computablePred.to_re

theorem algebraic_range (x : ℝ) : (∃ n, algebraicNames.val n = x) ↔ IsAlgebraic ℚ x := by
  constructor
  · rintro ⟨n,rfl⟩
    exact (integral n).isAlgebraic
  · intro h
    exact number_surj h.isIntegral


/-- Arbitrary comparisons reduce to the two primitive recursive sign tests
by computing a name of the difference. -/
theorem algebraic_comparisons :
    ComputablePred (fun p : ℕ × ℕ => algebraicNames.val p.1 < algebraicNames.val p.2) ∧
    ComputablePred (fun p : ℕ × ℕ => algebraicNames.val p.1 = algebraicNames.val p.2) := by
  let D := algebraicNames
  obtain ⟨n,hn⟩ := D.rat (-1)
  let f (p : ℕ × ℕ) := D.add p.1 (D.mul n p.2)
  have hf : Computable f := D.add_comp.comp .fst (D.mul_comp.comp (.const _) .snd)
  have he (p : ℕ × ℕ) : number (f p) = D.val p.1 - D.val p.2 := by
    change D.val (f p) = _
    simp [f,D.add_spec,D.mul_spec,hn,sub_eq_add_neg]
  have hl : PrimrecPred (fun i => number i < 0) := negative_pr label_pr label_good
  have hg : PrimrecPred (fun i => 0 < number i) := positive_pr label_pr label_good
  have hz : PrimrecPred (fun i => number i = 0) := by
    apply (hl.not.and hg.not).of_eq
    intro i
    exact ⟨fun h => le_antisymm (not_lt.mp h.2) (not_lt.mp h.1),
      fun h => by simp [h]⟩
  have pre (P : ℕ → Prop) (hp : PrimrecPred P) : ComputablePred (fun i => P (f i)) := by
    obtain ⟨hd,hc⟩ := hp
    exact ⟨fun i => hd (f i),hc.to_comp.comp hf⟩
  exact ⟨(pre _ hl).of_eq (fun p => by rw [he];exact sub_neg),
    (pre _ hz).of_eq (fun p => by rw [he];exact sub_eq_zero)⟩

end Plane.Focal.Exact
