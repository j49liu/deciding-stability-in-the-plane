import Plane.CubeDataUpper
import Plane.PadSmooth

/-! # Coordinate blocks for fields with linear padding -/
noncomputable section
namespace Plane.Euler.Cube
open Pad (Axis Extra component)
open Net (Pt)
variable {n : ℕ}

abbrev label (n : ℕ) : Fin (2+n) ≃ Axis n := finSumFinEquiv.symm

def blocks (n : ℕ) : V (2+n) ≃ₗᵢ[ℝ] Pt × Extra n where
  toLinearEquiv := (LinearEquiv.piCongrLeft' ℝ (fun _ : Fin (2+n) => ℝ) (label n)).trans
    (LinearEquiv.sumPiEquivProdPi ℝ (Fin 2) (Fin n) (fun _ => ℝ))
  norm_map' x := by
    let y := Pad.split (n := n) (x ∘ (label n).symm)
    change ‖y‖ = ‖x‖
    rw [Prod.norm_def]
    apply le_antisymm
    · exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
        fun i => norm_le_pi_norm x ((label n).symm (.inl i)))
        ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
        fun i => norm_le_pi_norm x ((label n).symm (.inr i)))
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr
    intro i
    obtain ⟨k,rfl⟩ := (label n).symm.surjective i
    cases k with
    | inl k => exact (norm_le_pi_norm y.1 k).trans (le_max_left _ _)
    | inr k => exact (norm_le_pi_norm y.2 k).trans (le_max_right _ _)

theorem blocks_component (x : V (2+n)) (j : Axis n) :
    component j (blocks n x) = x ((label n).symm j) := by cases j <;> rfl

theorem component_blocks_symm (x : Pt × Extra n) (j : Fin (2+n)) :
    (blocks n).symm x j = component (label n j) x := by
  simpa using (blocks_component ((blocks n).symm x) (label n j)).symm

def transport (F : Pt × Extra n → Pt × Extra n) : V (2+n) → V (2+n) :=
  (blocks n).symm ∘ F ∘ blocks n

end Plane.Euler.Cube
