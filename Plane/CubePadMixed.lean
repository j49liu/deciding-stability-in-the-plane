import Plane.CubePad

/-! # Derivative words in padded coordinates -/
noncomputable section
namespace Plane.Euler.Cube
open Pad (Axis Extra component)
open Net (Pt)
open scoped ContDiff
variable {n : ℕ}

theorem blocks_axis (j : Fin (2+n)) :
    blocks n (Data.axis j) = Pad.axis (label n j) := by
  obtain ⟨i,rfl⟩ := (label n).symm.surjective j
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext k
    change component (.inl k) (blocks n _) = _
    rw [blocks_component]
    cases i with
    | inl i =>
      fin_cases i <;> fin_cases k <;>
        simp [Data.axis,Pad.axis,Approx.axis]
    | inr i => simp [Data.axis,Pi.single_apply,Pad.axis,Fin.ext_iff]; omega
  · funext k
    change component (.inr k) (blocks n _) = _
    rw [blocks_component]
    cases i <;> simp [Data.axis,Pi.single_apply,Pad.axis,Fin.ext_iff]
    omega

private theorem mixed_contDiff {f : Pt × Extra n → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : List (Axis n)) : ContDiff ℝ ∞ (Pad.mixed w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    rw [Pad.mixed]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem mixed_blocks {f : Pt × Extra n → ℝ} (hf : ContDiff ℝ ∞ f) (w : List (Fin (2+n))) :
    Data.mixed w (f ∘ blocks n) = (Pad.mixed (w.map (label n)) f) ∘ blocks n := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext x
    simp only [Data.mixed,ih]
    rw [fderiv_comp x
      ((mixed_contDiff hf _).differentiable (by simp) _) (blocks n).differentiableAt,
      ContinuousLinearMap.comp_apply,LinearIsometryEquiv.fderiv]
    change fderiv ℝ _ _ (blocks n (Data.axis j)) = _
    rw [blocks_axis]
    rfl

end Plane.Euler.Cube
