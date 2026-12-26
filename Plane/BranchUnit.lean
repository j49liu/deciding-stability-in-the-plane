import Plane.BranchTangent

/-! # The exceptional power in the tangential derivative -/
noncomputable section
namespace Plane.Branch
open Chain Euler.Net Filter Topology
variable {e a : ℕ} {A : Poly} {v : ℕ → Pt → ℝ} {P : Pt → ℝ} {ψ : ℝ → ℝ}

def vertical : Pt := ![0,1]

def normal (P : Pt → ℝ) (ψ : ℝ → ℝ) (t : ℝ) :=
  fderiv ℝ P (path ψ t) vertical

def unitSeries (P : Pt → ℝ) (ψ : ℝ → ℝ) := jet (normal P ψ)

theorem Chart.normal_analytic (h : Chart e A a v P ψ) : AnalyticAt ℝ (normal P ψ) 0 := by
  let m := ContinuousLinearMap.apply ℝ ℝ vertical
  exact (m.analyticAt _).comp (h.analytic.fderiv.comp_of_eq (graph_analytic h) (graph_origin h))

theorem Chart.unit (h : Chart e A a v P ψ) : PowerSeries.constantCoeff (unitSeries P ψ) ≠ 0 := by
  have hh : HasDerivAt (fun y : ℝ => (![0,y]:Pt)) vertical 0 := by
    apply hasDerivAt_pi.mpr
    intro k
    fin_cases k
    · exact hasDerivAt_const 0 (0:ℝ)
    · exact hasDerivAt_id' 0
  have ha : HasFDerivAt P (fderiv ℝ P 0) ![0,0] := by
    rw [show (![0,0]:Pt) = 0 by ext i;fin_cases i <;> rfl]
    exact h.analytic.differentiableAt.hasFDerivAt
  rw [unitSeries,jet_const,normal,graph_origin h,← (ha.comp_hasDerivAt 0 hh).deriv]
  exact h.transverse

theorem Chart.vertical_eq (h : Chart e A a v P ψ) :
    ∀ᶠ t in 𝓝 (0:ℝ), restrict v ψ (diff (along e 1) A) t -
      restrict v ψ (diff (along e 0) A) t = t^a * normal P ψ t := by
  have ht := graph_tends h
  have he : Chain.eval v A =ᶠ[𝓝 0] (fun z : Pt => z 0 ^ a * P z) := h.factor
  filter_upwards [ht.eventually (direction_eval h.system A 1),
    ht.eventually (direction_eval h.system A 0),ht.eventually (he.fderiv (𝕜 := ℝ)),
    ht.eventually h.analytic.eventually_analyticAt] with t h₁ h₀ hf ha
  have hv : ray 1 1 - ray 0 1 = vertical := by
    ext k
    fin_cases k <;> simp [ray,vertical]
  change Chain.eval v _ (path ψ t) - Chain.eval v _ (path ψ t) = _
  rw [← h₁,← h₀,← map_sub,hv,hf]
  let g := fun y : ℝ => path ψ t + y • vertical
  have hg : HasDerivAt g vertical 0 := by
    simpa [g] using ((hasDerivAt_id' (0:ℝ)).smul_const vertical).const_add (path ψ t)
  have hz : g 0 = path ψ t := by simp [g]
  have hm : ∀ y, g y 0 = t := by simp [g,path,vertical]
  have hd : DifferentiableAt ℝ (fun z : Pt => z 0 ^ a * P z) (g 0) := by
    rw [hz]
    exact ((differentiableAt_apply 0 (path ψ t)).pow a).mul ha.differentiableAt
  have hl := hd.hasFDerivAt.comp_hasDerivAt 0 hg
  have hp : HasFDerivAt P (fderiv ℝ P (path ψ t)) (g 0) := by rw [hz]; exact ha.differentiableAt.hasFDerivAt
  simp only [Function.comp_def,hm,hz] at hl
  exact hl.unique ((hp.comp_hasDerivAt 0 hg).const_mul (t^a))


theorem Chart.power (h : Chart e A a v P ψ) :
    jet (fun t => restrict v ψ (diff (along e 1) A) t - restrict v ψ (diff (along e 0) A) t) =
      PowerSeries.X ^ a * unitSeries P ψ := by
  have ht : AnalyticAt ℝ (fun t : ℝ => t ^ a) 0 := by fun_prop
  have hj : jet (fun t : ℝ => t ^ a) = PowerSeries.X ^ a :=
    (jet_pow analyticAt_id a).trans (congrArg (· ^ a) jet_X)
  rw [jet_congr h.vertical_eq,jet_mul ht h.normal_analytic,hj]
  rfl

theorem Chart.action (h : Chart e A a v P ψ) (B : Poly) :
    jet (restrict v ψ (tangent e A B)) =
      Return.Indicial.step a (unitSeries P ψ) (jet (restrict v ψ B)) := by
  rw [h.step,h.power,Return.Indicial.step]

end Plane.Branch
