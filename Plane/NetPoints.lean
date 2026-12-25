import Plane.Mesh
import Plane.Rational

/-! # Rational planar points and exact comparisons in the maximum norm -/

noncomputable section
namespace Plane.Euler.Net
open Scalar.Numeric

abbrev Pt := Fin 2 → ℝ
abbrev Code := QCode × QCode

def unpack (i : ℕ) : Code := (Encodable.decode (α := Code) i).getD (natQ 0,natQ 0)

theorem unpack_pr : Primrec unpack := Primrec.option_getD.comp .decode (.const _)

@[simp] theorem unpack_encode (v : Code) : unpack (Encodable.encode v) = v := by
  rw [unpack,Encodable.encodek]
  rfl

def pt (i : ℕ) : Pt := ![val (unpack i).1,val (unpack i).2]

@[simp] theorem pt_zero (i : ℕ) : pt i 0 = val (unpack i).1 := rfl
@[simp] theorem pt_one (i : ℕ) : pt i 1 = val (unpack i).2 := rfl

theorem norm_point (v : Pt) : ‖v‖ = max |v 0| |v 1| := by
  refine le_antisymm ?_ (max_le (norm_le_pi_norm v 0) (norm_le_pi_norm v 1))
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

def normQ (v : Code) : QCode :=
  if ltQ (absQ v.1) (absQ v.2) then absQ v.2 else absQ v.1

theorem normQ_pr : Primrec normQ :=
  Primrec.ite (ltQ_pr.comp (absQ_pr.comp .fst) (absQ_pr.comp .snd))
    (absQ_pr.comp .snd) (absQ_pr.comp .fst)

@[simp] theorem normQ_val (i : ℕ) : val (normQ (unpack i)) = ‖pt i‖ := by
  rw [norm_point,pt_zero,pt_one,normQ]
  split
  · rename_i h
    rw [ltQ_iff,abs_val,abs_val] at h
    rw [abs_val,max_eq_right h.le]
  · rename_i h
    rw [ltQ_iff,abs_val,abs_val,not_lt] at h
    rw [abs_val,max_eq_left h]

def rat (a b : ℕ) := mulQ (natQ a) (invQ (natQ b))

theorem rat_pr : Primrec₂ rat :=
  (mulQ_pr.comp (natQ_pr.comp Primrec.fst) (invQ_pr.comp (natQ_pr.comp Primrec.snd))).to₂

@[simp] theorem rat_val (a b : ℕ) : val (rat a b) = (a:ℝ)/b := by
  simp [rat,div_eq_mul_inv]

abbrev Test := ℕ × ℕ × ℕ × ℕ × ℕ

private theorem norm_pr : Primrec (fun z : Test => normQ (unpack z.1)) :=
  normQ_pr.comp (unpack_pr.comp .fst)

private theorem left_pr : Primrec (fun z : Test => rat z.2.1 z.2.2.1) :=
  rat_pr.comp (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd))

private theorem right_pr : Primrec (fun z : Test => rat z.2.2.2.1 z.2.2.2.2) :=
  rat_pr.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))

theorem near_pr : PrimrecPred (fun z : Test =>
    ‖pt z.1‖ + (z.2.2.2.1:ℝ)/z.2.2.2.2 < (z.2.1:ℝ)/z.2.2.1) :=
  (ltQ_pr.comp (addQ_pr.comp norm_pr right_pr) left_pr).of_eq fun _ => by simp [ltQ_iff]

theorem far_pr : PrimrecPred (fun z : Test =>
    (z.2.1:ℝ)/z.2.2.1 + (z.2.2.2.1:ℝ)/z.2.2.2.2 < ‖pt z.1‖) :=
  (ltQ_pr.comp (addQ_pr.comp left_pr right_pr) norm_pr).of_eq fun _ => by simp [ltQ_iff]

end Plane.Euler.Net
