import Plane.SmoothDataBounds
import Plane.SmoothDataValue

/-! # Uniform stability upper bounds from valid derivative table programs -/
noncomputable section
namespace Plane.Approx.Data
open Euler Euler.Net Scalar Rates

def oracle (s : Fin 2 → Source) : Oracle :=
  ⟨limit s,point s,limit_re s,point_re s⟩

theorem accurate {s : Fin 2 → Source} {e : ℕ} {F : Pt → Pt}
    (h : ∀ i, Good (s i) e (fun x => F x i)) (hd : ContDiff ℝ 1 F) :
    Accurate (oracle s) e F := by
  have hl := limits h (fun i => ((contDiff_pi.mp hd) i).differentiable (by simp))
  refine ⟨fun R => (hl R).1,fun R => (hl R).2,?_,?_⟩
  · intro d hn i
    obtain ⟨a,ha⟩ := ((h 0).sample_at hn i).1
    obtain ⟨b,hb⟩ := ((h 1).sample_at hn i).1
    exact ⟨_,(a,b),rfl,ha,hb⟩
  · rintro d hn i _ ⟨u,rfl,h₀,h₁⟩
    rw [norm_point,Pi.sub_apply,Pi.sub_apply,pt_zero,pt_one,unpack_encode]
    exact max_le (((h 0).sample_at hn i).2 _ h₀) (((h 1).sample_at hn i).2 _ h₁)

theorem upper {s : Fin 2 → Source} {D : ℕ → Prop} {F : ℕ → Pt → Pt}
    (h : ∀ e, D e → ∀ i, Good (s i) e (fun x => F e x i))
    (hd : ∀ e, D e → ContDiff ℝ 1 (F e)) (hz : ∀ e, D e → F e 0 = 0) :
    Upper PiThree D (fun e => ODE.LS (F e)) ∧ Upper SigmaThree D (fun e => ODE.LAS (F e)) ∧
      Upper PiTwo D (fun e => ODE.GAS (F e)) :=
  planar_upper (fun e he => (hd e he).locallyLipschitz) hz
    (fun e he => accurate (h e he) (hd e he))

theorem uniform_upper {F : ℕ → Pt → Pt} (hu : ∀ i, Uniform (fun e x => F e x i))
    (hd : ∀ e, ContDiff ℝ 1 (F e)) (hz : ∀ e, F e 0 = 0) :
    Upper PiThree (fun _ => True) (fun e => ODE.LS (F e)) ∧
    Upper SigmaThree (fun _ => True) (fun e => ODE.LAS (F e)) ∧
    Upper PiTwo (fun _ => True) (fun e => ODE.GAS (F e)) := by
  choose s hs using fun i => of_uniform (hu i)
  exact upper (s := s) (fun e _ i => hs i e) (fun e _ => hd e) (fun e _ => hz e)

end Plane.Approx.Data
