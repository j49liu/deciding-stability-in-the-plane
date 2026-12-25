import Plane.MeshODE
import Plane.NetRoutines

/-! # The three uniform bounds from rational field values in the plane -/
namespace Plane.Euler.Net
open Scalar Rates

theorem planar_upper {D : ℕ → Prop} {X : ℕ → Pt → Pt} {o : Oracle}
    (hF : ∀ e, D e → LocallyLipschitz (X e)) (hz : ∀ e, D e → X e 0 = 0)
    (hv : ∀ e, D e → Accurate o e (X e)) :
    Upper PiThree D (fun e => ODE.LS (X e)) ∧ Upper SigmaThree D (fun e => ODE.LAS (X e)) ∧
      Upper PiTwo D (fun e => ODE.GAS (X e)) :=
  ode_upper hF hz (fun e h => valid (hv e h))

end Plane.Euler.Net
