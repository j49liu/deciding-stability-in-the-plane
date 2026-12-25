import Plane.MeshCorrect
import Plane.MeshRE

/-! # Uniform upper bounds from rational Euler steps and local bounds -/
namespace Plane.Euler
open Scalar Rates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {D : ℕ → Prop} {f : ℕ → Evolution E} {F : ℕ → E → E}
  {g : Grid E} {p : Routines}
  (hr : ∀ e, D e → Traces (f e) (F e)) (hv : ∀ e, D e → Valid g p e (F e))

def observations (hr : ∀ e, D e → Traces (f e) (F e))
    (hv : ∀ e, D e → Valid g p e (F e)) : Observations D f where
  outside := Exit g p
  globalEntry e m t := Entry g p e (m+1) 1 m (t+1)
  localEntry e k m t := Entry g p e 1 (k+1) m (t+1)
  outside_re := exit_re g p
  global_re := global_re g p
  local_re := local_re g p
  outside_spec e he := exit_spec (hr e he) (hv e he)
  global_spec e he m t := by
    simpa using entry_spec (hr e he) (hv e he) (m+1) 1 m (t+1) one_pos
  local_spec e he k m t := by
    simpa using entry_spec (hr e he) (hv e he) 1 (k+1) m (t+1) (by omega)

include hr hv in
theorem upper :
    Upper PiThree D (fun e => (f e).LS) ∧ Upper SigmaThree D (fun e => (f e).LAS) ∧
      Upper PiTwo D (fun e => (f e).GAS) :=
  ⟨ls_upper (observations hr hv),las_upper (observations hr hv),gas_upper (observations hr hv)⟩

end Plane.Euler
