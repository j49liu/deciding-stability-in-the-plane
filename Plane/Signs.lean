import Plane.Radial

/-! # Exact one-variable tests for rotating planar fields -/
namespace Plane.Radial
open Plane.ODE
variable {A : ℝ → ℝ}

theorem stable (h : ContDiff ℝ 1 A) :
    LS (field A) ↔ ∀ ε : ℝ, 0 < ε → ∃ s, 0 < s ∧ s < ε ∧ A s ≤ 0 := by
  rw [ls h,Scalar.ls_iff (line_lip h) (by simp [line])]
  constructor
  · intro hl ε he
    obtain ⟨x,hx,hb,hs⟩ := (hl (Real.sqrt ε) (Real.sqrt_pos.mpr he)).2
    exact ⟨x^2,by positivity,by nlinarith [Real.sq_sqrt he.le],nonpos_of_mul_nonpos_left hs hx⟩
  · intro hl ε he
    obtain ⟨s,hs,hb,ha⟩ := hl (ε^2) (by positivity)
    have hp := Real.sqrt_pos.mpr hs
    have ht : Real.sqrt s < ε := by nlinarith [Real.sq_sqrt hs.le]
    refine ⟨⟨-Real.sqrt s,neg_lt_neg ht,neg_neg_of_pos hp,?_⟩,⟨_,hp,ht,?_⟩⟩
    · rw [line,neg_sq,Real.sq_sqrt hs.le]
      exact mul_nonneg_of_nonpos_of_nonpos ha (by linarith)
    · rw [line,Real.sq_sqrt hs.le]
      exact mul_nonpos_of_nonpos_of_nonneg ha hp.le

theorem inward {x : ℝ} (hx : x ≠ 0) : x * line A x < 0 ↔ A (x^2) < 0 := by
  rw [line,← mul_assoc,mul_comm x, mul_assoc,← sq]
  exact ⟨fun h => lt_of_not_ge fun hn => (not_lt.mpr (mul_nonneg hn (sq_nonneg _))) h,
    fun h => mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero hx)⟩

theorem local_attract (h : ContDiff ℝ 1 A) :
    LAS (field A) ↔ ∃ r : ℝ, 0 < r ∧ ∀ s, 0 < s → s < r → A s < 0 := by
  rw [las h,Scalar.las_iff (line_lip h) (by simp [line])]
  constructor
  · rintro ⟨r,hr,hl⟩
    refine ⟨r^2,by positivity,fun s hs ht => ?_⟩
    have hp := Real.sqrt_pos.mpr hs
    have hb : |Real.sqrt s| < r := by
      rw [abs_of_pos hp]
      nlinarith [Real.sq_sqrt hs.le]
    simpa [Real.sq_sqrt hs.le] using (inward hp.ne').mp (hl _ hp.ne' hb)
  · rintro ⟨r,hr,hl⟩
    refine ⟨Real.sqrt r,Real.sqrt_pos.mpr hr,fun x hx hb => (inward hx).mpr ?_⟩
    exact hl _ (sq_pos_of_ne_zero hx) (by nlinarith [abs_nonneg x,sq_abs x,Real.sq_sqrt hr.le])

theorem global_attract (h : ContDiff ℝ 1 A) :
    GAS (field A) ↔ ∀ s, 0 < s → A s < 0 := by
  rw [gas h,Scalar.gas_iff (line_lip h) (by simp [line])]
  constructor
  · intro hl s hs
    have hp := (Real.sqrt_pos.mpr hs).ne'
    simpa [Real.sq_sqrt hs.le] using (inward hp).mp (hl _ hp)
  · exact fun hl _ hx => (inward hx).mpr (hl _ (sq_pos_of_ne_zero hx))

end Plane.Radial
