import Plane.ApproxTube

/-! # Polynomial control in the reciprocal squared radius -/
noncomputable section
namespace Plane.Approx
open Euler.Net

def D (_ : ℕ) : Set Pt := {p | p ≠ 0}
def t (p : Pt) := (p 0 ^ 2 + p 1 ^ 2)⁻¹

def radial (_ : ℕ) := t

theorem weight : Weight D radial := ⟨fun _ _ _ => by unfold radial t; positivity⟩

theorem t_lower (c : Center) (hc : c ∈ domain D) : 1 + t c.2.2 ≤ scale radial c := by
  have ht := weight.nonneg c.1 c.2.2 hc.1
  unfold radial at ht
  apply le_mul_of_one_le_left (by linarith)
  linarith [Nat.cast_nonneg (α := ℝ) c.1,Nat.cast_nonneg (α := ℝ) c.2.1]

theorem reciprocal : Tube D radial (fun _ => t) := by
  have h := ((Tube.coord weight 0).pow weight 2).add weight ((Tube.coord weight 1).pow weight 2)
  apply h.inv weight
  refine ⟨1,fun c hc => ?_⟩
  have hd : 0 < c.2.2 0 ^ 2 + c.2.2 1 ^ 2 := by
    by_contra! hn
    have h0 : c.2.2 0 = 0 := by nlinarith [sq_nonneg (c.2.2 1)]
    have h1 : c.2.2 1 = 0 := by nlinarith [sq_nonneg (c.2.2 0)]
    apply hc.1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  rw [pow_one,abs_of_pos hd]
  have hu : t c.2.2 ≤ scale radial c := by linarith [t_lower c hc]
  simpa only [t,inv_inv] using inv_anti₀ (inv_pos.mpr hd) hu

end Plane.Approx
