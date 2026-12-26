import Plane.Approx

/-! # Controlling directional derivatives by Fréchet derivatives -/
noncomputable section
namespace Plane.Approx
open Euler.Net
open scoped ContDiff

variable {f : Pt → ℝ}

@[simp] theorem norm_axis (b : Bool) : ‖axis b‖ = 1 := by
  cases b <;> simp [norm_point,axis]

theorem mixed_smooth (h : ContDiff ℝ ∞ f) (w : List Bool) :
    ContDiff ℝ ∞ (mixed w f) := by
  induction w with
  | nil => exact h
  | cons b w ih =>
    rw [mixed]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem mixed_le (h : ContDiff ℝ ∞ f) (w : List Bool) (n : ℕ) (x : Pt) :
    ‖iteratedFDeriv ℝ n (mixed w f) x‖ ≤ ‖iteratedFDeriv ℝ (n+w.length) f x‖ := by
  induction w generalizing n with
  | nil => exact le_rfl
  | cons b w ih =>
    have ha : ContDiff ℝ ∞ (fderiv ℝ (mixed w f)) :=
      (mixed_smooth h w).fderiv_right (by simp)
    have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    rw [mixed,show n+(b::w).length = n+1+w.length by simp;omega]
    apply le_trans _ (ih (n+1))
    rw [← norm_iteratedFDeriv_fderiv]
    apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
    intro m
    rw [iteratedFDeriv_clm_apply_const_apply ha hn]
    apply le_trans (ContinuousLinearMap.le_opNorm _ _)
    rw [norm_axis,mul_one]
    exact ContinuousMultilinearMap.le_opNorm _ _

end Plane.Approx
