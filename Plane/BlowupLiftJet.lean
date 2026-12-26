import Plane.BlowupLiftChain
import Plane.BlowupAnalytic
import Plane.ProbeCoords

/-!
# The maximal exceptional factor and the actual lifted orbit

The signed determinant divides the time multiplier in the adjugate
equation. Removing a common exceptional power multiplies the new time
multiplier by that power. No time endpoint is assumed for either lift.
-/
noncomputable section
namespace Plane.BlowupLift
open Filter Set Topology Euler.Net AlgebraicSeries
open Escape (coords)

variable {z : ℝ → ℂ} {F G : ℂ → ℂ} {a : ℝ → ℝ} {p : Chart} {m : ℕ}

theorem Chart.coords_project (p : Chart) (w : ℂ) :
    coords (p.project w) = BlowupJet.chart p.swap p.center (coords w) := by
  rcases p with ⟨s,c⟩
  funext i
  cases s <;> fin_cases i <;> rfl

theorem Chart.coords_adj (p : Chart) (F : ℂ → ℂ) (w : ℂ) :
    coords (p.adj F w) = BlowupJet.adj p.swap p.center (coords w)
      (pointField F (BlowupJet.chart p.swap p.center (coords w))) := by
  rw [← coords_project,pointField_coords]
  rcases p with ⟨s,c⟩
  funext i
  cases s <;> fin_cases i <;>
    simp [adj,numerator,field,orient,BlowupJet.adj,BlowupJet.sign,BlowupJet.first,
      BlowupJet.second,project] <;> ring

def Named (A : Index → Pt) (F : ℂ → ℂ) :=
  ∀ᶠ w : Pt in 𝓝 0, HasSum (term A w) (pointField F w)

theorem Named.analytic {A : Index → Pt} (h : Named A F) : AnalyticAt ℝ F 0 := by
  have ha : AnalyticAt ℝ (pointField F) (coords 0) := by
    simpa only [map_zero] using (BlowupJet.expansion h).1.analyticAt
  simpa [Function.comp_def,pointField] using
    ((coords.symm.analyticAt _).comp (ha.comp (coords.analyticAt (0:ℂ))))

def Divided (p : Chart) (m : ℕ) (F G : ℂ → ℂ) :=
  ∀ᶠ w in 𝓝 (0:ℂ), p.adj F w = w.re ^ m • G w

theorem Named.divide {A : Index → Pt} (h : Named A F) (ha : A ≠ 0) (p : Chart) :
    ∃ m G, BlowupJet.Leading m (BlowupJet.numerator p.swap p.center A) ∧
      Named (BlowupJet.divide m (BlowupJet.numerator p.swap p.center A)) G ∧
      Divided p m F G := by
  obtain ⟨m,H,hm,_,he,hg⟩ := BlowupJet.maximal_lift p.swap p.center h ha
  let G := coords.symm ∘ H ∘ coords
  refine ⟨m,G,hm,?_,?_⟩
  · simpa [Named,G,pointField,Function.comp_def] using he
  have hc : Tendsto coords (𝓝 (0:ℂ)) (𝓝 (0:Pt)) :=
    by simpa using coords.continuous.continuousAt.tendsto (x := (0:ℂ))
  filter_upwards [hc.eventually hg] with w hw
  apply coords.injective
  rw [p.coords_adj,map_smul]
  simpa [G] using hw.1

def dividedWeight (p : Chart) (m : ℕ) (z : ℝ → ℂ) (a : ℝ → ℝ) (t : ℝ) :=
  p.weight z a t * (p.lift (z t)).re ^ m

theorem Arc.divide (h : Arc F z a) (hp : p.Meets z) (hd : Divided p m F G)
    (hg : AnalyticAt ℝ G 0) :
    Arc G (p.lift ∘ z) (dividedWeight p m z a) := by
  have ht := h.transform hp
  refine ⟨hg,hp.2,?_⟩
  filter_upwards [ht.regular,hp.1,ht.cont_re,hp.2.eventually hd] with t hh hn hc he
  refine ⟨hh.1,mul_ne_zero hh.2.1 (pow_ne_zero m hn),hh.2.2.1.mul (hc.pow m),?_⟩
  have hv := hh.2.2.2
  rw [he,← mul_smul] at hv
  exact hv

def child (A : Index → Pt) (p : Chart) (m : ℕ) :=
  BlowupJet.divide m (BlowupJet.numerator p.swap p.center A)

theorem Arc.maximal {A : Index → Pt} (h : Arc F z a) (hp : p.Meets z)
    (hF : Named A F) (ha : A ≠ 0) :
    ∃ m G, BlowupJet.Leading m (BlowupJet.numerator p.swap p.center A) ∧
      Named (child A p m) G ∧ Divided p m F G ∧
      Arc G (p.lift ∘ z) (dividedWeight p m z a) ∧ Directed (p.lift ∘ z) := by
  obtain ⟨m,G,hm,hn,hd⟩ := hF.divide ha p
  have hh := h.divide hp hd hn.analytic
  exact ⟨m,G,hm,hn,hd,hh,hh.direction hp.1⟩

end Plane.BlowupLift
