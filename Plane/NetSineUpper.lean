import Plane.MeshODE
import Plane.NetSine

/-! # Uniform upper bounds for planar fields given by fixed sine formulas -/
namespace Plane.Euler.Net
open Scalar Rates

theorem sine_upper {D : ℕ → Prop} {F : ℕ → Pt → Pt}
    (h : ∀ i, Sine (fun e z => F e z i)) (hz : ∀ e, D e → F e 0 = 0) :
    Upper PiThree D (fun e => ODE.LS (F e)) ∧ Upper SigmaThree D (fun e => ODE.LAS (F e)) ∧
      Upper PiTwo D (fun e => ODE.GAS (F e)) := by
  obtain ⟨p,hp⟩ := sine_routines h
  refine ode_upper (g := grid) (p := p) ?_ hz (fun e _ => hp e)
  intro e _
  have hd : ContDiff ℝ 1 (F e) := contDiff_pi.mpr
    (fun i => (h i).analytic e |>.contDiff)
  exact hd.locallyLipschitz

end Plane.Euler.Net
