import Plane.ZoomData
import Plane.ZoomDynamics

/-! # The inversion family with a common Lipschitz and inward bound -/
noncomputable section
namespace Plane.Escape.Zoom
open Index Scalar

/-- Remark 4.4. A power of the parameter dilates the coordinates before the
time change. The exponent and the clock multiplier are fixed for the family. -/
theorem uniform_inversion :
    ∃ (H : Formula) (M d : ℕ) (L : NNReal), EscapeFamily H M ∧
      Attractive (family H M d) ∧
      (∀ e, LipschitzWith L (family H M d e)) ∧
      (∀ e w, 1 ≤ ‖w‖ →
        inner ℝ w (family H M d e w) ≤ -Real.exp (1 - Real.exp 1) * ‖w‖^2) ∧
      (∀ e, Pole.OnCompact (family H M d e)) ∧
      (∀ j, Approx.Uniform (fun e p => coords (family H M d e (coords.symm p)) j)) ∧
      Complete PiTwo (fun e => ODE.LS (family H M d e)) ∧
      Complete PiTwo (fun e => ODE.LAS (family H M d e)) ∧
      Complete PiTwo (fun e => ODE.GAS (family H M d e)) := by
  obtain ⟨H,M,h⟩ := escape_theorem
  obtain ⟨d,L,ha,hl⟩ := common h
  obtain ⟨hg,ht⟩ := data h ha
  obtain ⟨h₁,h₂,h₃,_⟩ := ha.complexity
  exact ⟨H,M,d,L,h,ha,hl,inward h d,hg,ht,h₁,h₂,h₃⟩

end Plane.Escape.Zoom
