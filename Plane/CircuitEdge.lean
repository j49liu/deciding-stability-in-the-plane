import Plane.CircuitEdgeFlow
import Plane.CircuitLabels

/-! # Straightening the regular exceptional edge -/
noncomputable section
namespace Plane.Foliate.Circuit.Edge
open Euler.Net AlgebraicSeries Resolve Filter Topology Set Real BlowupLift BlowupJet
open Escape (coords)

def point (i : Bool) (x y z : ℝ) : ℂ := ⟨sign i * (x * exp z), y⟩
def path (z : P → ℝ) (i : Bool) (x y : ℝ) := point i x y (z (x,y))

theorem point_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {x y z : E → ℝ} (i : Bool) (hx : AnalyticAt ℝ x p)
    (hy : AnalyticAt ℝ y p) (hz : AnalyticAt ℝ z p) :
    AnalyticAt ℝ (fun u => point i (x u) (y u) (z u)) p :=
  analytic_pair (analyticAt_const.mul (hx.mul hz.rexp)) hy

theorem path_zero (z : P → ℝ) (i : Bool) : path z i 0 0 = 0 := by
  simp [path,point,Complex.ext_iff]

theorem path_near {z : P → ℝ} (hz : AnalyticAt ℝ z 0) (i : Bool) :
    Tendsto (fun p : P => path z i p.1 p.2) (𝓝 0) (𝓝 0) := by
  rw [← path_zero z i]
  exact (point_analytic i analyticAt_fst analyticAt_snd hz).continuousAt

variable {A : Jet} {F : Pt → Pt}

theorem chart (hf : Expansion A F) (hi : Inv A false) (hy : A (0,0) 1 ≠ 0) (i : Bool) :
    ∃ z : P → ℝ, AnalyticAt ℝ z 0 ∧ (∀ᶠ x in 𝓝 (0:ℝ), path z i x 0 = ⟨sign i*x,0⟩) ∧
      ∀ᶠ p in 𝓝 (0:P), let w := path z i p.1 p.2
        HasDerivAt (path z i p.1) ((complexify F w).im⁻¹ • complexify F w) p.2 := by
  obtain ⟨g,hg,_,he⟩ := hi.factor hf
  let v := complexify F
  let a := fun w : ℂ => g (coords w) / (v w).im
  have hv : AnalyticAt ℝ v 0 := (named hf).analytic
  have hn : (v 0).im ≠ 0 := by
    change F (coords 0) 1 ≠ 0
    rw [map_zero,hf.center]
    exact hy
  have him : AnalyticAt ℝ (fun w => (v w).im) 0 := (Complex.imCLM.analyticAt _).comp hv
  have ha : AnalyticAt ℝ a 0 :=
    (hg.comp_of_eq (coords.analyticAt 0) (map_zero _)).div him hn
  let B (q : ℝ × P) := point i q.1 q.2.1 q.2.2
  have hb : AnalyticAt ℝ B 0 := point_analytic i analyticAt_fst
    (analyticAt_fst.comp analyticAt_snd) (analyticAt_snd.comp analyticAt_snd)
  have h₀ : B 0 = 0 := by simp [B,point,Complex.ext_iff]
  obtain ⟨z,hz,hx,hd⟩ := solve (ha.comp_of_eq hb h₀)
  refine ⟨z,hz,hx.mono (fun x hx => by simp [path,point,hx]),?_⟩
  have ht : ∀ᶠ w in 𝓝 (0:ℂ), (v w).re = w.re*g (coords w) ∧ (v w).im ≠ 0 := by
    have hu : Tendsto coords (𝓝 (0:ℂ)) (𝓝 0) := by simpa using coords.continuous.tendsto 0
    exact (hu.eventually he).and (him.continuousAt.eventually_ne hn)
  filter_upwards [hd,(path_near hz i).eventually ht] with p hp hu
  let w := path z i p.1 p.2
  have h : HasDerivAt (fun t => z (p.1,t)) (a w) p.2 := hp
  have H := deriv_pair ((h.exp.const_mul p.1).const_mul (sign i)) (hasDerivAt_id' p.2)
  convert! H using 1
  symm
  apply Complex.ext <;> simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul]
  · change sign i * (p.1 * (exp (z p) * a w)) = (v w).im⁻¹ * (v w).re
    rw [show (v w).re = w.re*g (coords w) from hu.1]
    change _ = _ * (sign i * (p.1 * exp (z p)) * _)
    unfold a
    ring
  exact (inv_mul_cancel₀ hu.2).symm

end Plane.Foliate.Circuit.Edge
