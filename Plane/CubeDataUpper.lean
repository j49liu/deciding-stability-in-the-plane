import Plane.CubeDataBounds
import Plane.CubeDataValue

/-! # Uniform stability upper bounds from valid derivative table programs -/
noncomputable section
namespace Plane.Euler.Cube.Data
open Scalar Rates

variable {n : ℕ}

def oracle (s : Fin n → Source n) : Net.Oracle :=
  ⟨limit s,point s,limit_re s,point_re s⟩

theorem accurate {s : Fin n → Source n} {e : ℕ} {F : V n → V n}
    (h : ∀ i, Good (s i) e (fun x => F x i)) (hd : ContDiff ℝ 1 F) :
    Accurate (oracle s) e F := by
  have hl := limits h (fun i => ((contDiff_pi.mp hd) i).differentiable (by simp))
  refine ⟨fun R => (hl R).1,fun R => (hl R).2,?_,?_⟩
  · intro d hn i
    choose v hv using fun k => ((h k).sample_at hn i).1
    exact ⟨encode v,fun k => by rw [unpack_encode]; exact hv k⟩
  · intro d hn i j hj
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    exact ((h k).sample_at hn i).2 _ (hj k)

theorem upper {s : Fin n → Source n} {D : ℕ → Prop} {F : ℕ → V n → V n}
    (h : ∀ e, D e → ∀ i, Good (s i) e (fun x => F e x i))
    (hd : ∀ e, D e → ContDiff ℝ 1 (F e)) (hz : ∀ e, D e → F e 0 = 0) :
    Upper PiThree D (fun e => ODE.LS (F e)) ∧ Upper SigmaThree D (fun e => ODE.LAS (F e)) ∧
      Upper PiTwo D (fun e => ODE.GAS (F e)) :=
  Cube.upper (fun e he => (hd e he).locallyLipschitz) hz
    (fun e he => accurate (h e he) (hd e he))

theorem uniform_upper {F : ℕ → V n → V n} (hu : ∀ i, Uniform (fun e x => F e x i))
    (hd : ∀ e, ContDiff ℝ 1 (F e)) (hz : ∀ e, F e 0 = 0) :
    Upper PiThree (fun _ => True) (fun e => ODE.LS (F e)) ∧
    Upper SigmaThree (fun _ => True) (fun e => ODE.LAS (F e)) ∧
    Upper PiTwo (fun _ => True) (fun e => ODE.GAS (F e)) := by
  choose s hs using fun i => of_uniform (hu i)
  exact upper (s := s) (fun e _ i => hs i e) (fun e _ => hd e) (fun e _ => hz e)

end Plane.Euler.Cube.Data
