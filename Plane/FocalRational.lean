import Plane.FocalSearch
import Plane.Rational

/-! # Concrete names for rational Taylor coefficients -/
noncomputable section
namespace Plane.Focal.Exact
open _root_.Scalar.Numeric Denumerable Encodable

private def q (n : ℕ) := ofNat QCode n
private theorem q_pr : Primrec q := Primrec.ofNat _

private theorem rat_q (x : ℚ) : ∃ k, _root_.Scalar.Numeric.val (q k) = x := by
  let code : QCode := (x.num.toNat,(-x.num).toNat,x.den-1)
  have he := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg x.num)
  push_cast at he
  refine ⟨encode code,?_⟩
  rw [q,ofNat_encode,Rat.cast_def]
  simp only [_root_.Scalar.Numeric.val,code,he,Nat.cast_pred x.den_pos,sub_add_cancel]

private theorem eq_q : PrimrecPred (fun p : ℕ × ℕ => _root_.Scalar.Numeric.val (q p.1) = _root_.Scalar.Numeric.val (q p.2)) := by
  have h₁ := ltQ_pr.comp (q_pr.comp (Primrec.fst (β := ℕ))) (q_pr.comp .snd)
  have h₂ := ltQ_pr.comp (q_pr.comp (Primrec.snd (α := ℕ))) (q_pr.comp .fst)
  apply (h₁.not.and h₂.not).of_eq
  intro p
  simp only [ltQ_iff,not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

/-- Signed numerator pairs and positive denominators. -/
def rationalNames : Exact where
  val i := _root_.Scalar.Numeric.val (q i)
  rat := rat_q
  add i j := encode (addQ (q i) (q j))
  mul i j := encode (mulQ (q i) (q j))
  add_comp := (Primrec.encode.comp (addQ_pr.comp (q_pr.comp .fst)
    (q_pr.comp .snd))).to_comp
  mul_comp := (Primrec.encode.comp (mulQ_pr.comp (q_pr.comp .fst)
    (q_pr.comp .snd))).to_comp
  add_spec i j := by rw [q,ofNat_encode,add_val]
  mul_spec i j := by rw [q,ofNat_encode,mul_val]
  eq_re := eq_q.computablePred.to_re
  neg_re := ((ltQ_pr.comp q_pr (.const (natQ 0))).of_eq
    (q := fun n => _root_.Scalar.Numeric.val (q n) < 0) (by simp [ltQ_iff])).computablePred.to_re
  pos_re := ((ltQ_pr.comp (.const (natQ 0)) q_pr).of_eq
    (q := fun n => 0 < _root_.Scalar.Numeric.val (q n)) (by simp [ltQ_iff])).computablePred.to_re

end Plane.Focal.Exact
