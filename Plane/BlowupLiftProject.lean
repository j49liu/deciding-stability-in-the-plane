import Plane.BlowupLiftJet
import Plane.BlowupLiftClock

/-! # Projection of a lifted arc through an endpoint on the divisor -/
noncomputable section
namespace Plane.BlowupLift
open Filter Set Topology

variable {q : ℝ → ℂ} {F G : ℂ → ℂ} {a : ℝ → ℝ} {p : Chart} {m : ℕ}

theorem Chart.project_deriv {t b : ℝ}
    (hd : HasDerivAt q (b • p.adj F (q t)) t) :
    HasDerivAt (p.project ∘ q) ((b * p.det (q t)) • F (p.project (q t))) t := by
  have hu := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hv := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hh := deriv_orient p.swap (deriv_pair hu (hu.mul (hv.add_const p.center)))
  convert! hh using 1
  rcases p with ⟨s,c⟩
  cases s <;> apply Complex.ext <;>
    simp [det,adj,numerator,field,orient,project] <;> ring

def projectWeight (p : Chart) (m : ℕ) (q : ℝ → ℂ) (a : ℝ → ℝ) (t : ℝ) :=
  a t / ((q t).re ^ m) * p.det (q t)

/-- The projected time multiplier is the old multiplier times the signed
Jacobian determinant divided by the exceptional factor. -/
theorem Arc.project (h : Arc G q a) (hf : AnalyticAt ℝ F 0) (hd : Divided p m F G)
    (hn : ∀ᶠ t in atTop, (q t).re ≠ 0) :
    Arc F (p.project ∘ q) (projectWeight p m q a) where
  analytic := hf
  limit := by simpa using (p.analytic_project 0).continuousAt.tendsto.comp h.limit
  regular := by
    filter_upwards [h.regular,hn,h.limit.eventually hd,h.cont_re] with t ht hx he hc
    have hdet : p.det (q t) ≠ 0 := by unfold Chart.det; split <;> simp [hx]
    have hpow := pow_ne_zero m hx
    refine ⟨?_,mul_ne_zero (div_ne_zero ht.2.1 hpow) hdet,?_,Chart.project_deriv ?_⟩
    · change orient p.swap (horizontal p.center (q t)) ≠ 0
      exact (orient_ne ..).mpr fun e => hx (congrArg Complex.re e)
    · apply (ht.2.2.1.div (hc.pow m) hpow).mul
      unfold Chart.det
      split
      · exact hc.neg
      · exact hc
    rw [he,← mul_smul,div_mul_cancel₀ _ hpow]
    exact ht.2.2.2

theorem recover_weight (p : Chart) (m : ℕ) {z : ℝ → ℂ} (hp : p.Meets z) (a : ℝ → ℝ) :
    projectWeight p m (p.lift ∘ z) (dividedWeight p m z a) =ᶠ[atTop] a := by
  filter_upwards [hp.1] with t ht
  have hh : p.det (p.lift (z t)) ≠ 0 := by unfold Chart.det; split <;> simp [ht]
  simp only [projectWeight,dividedWeight,Chart.weight,Function.comp_apply]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero m ht),div_mul_cancel₀ _ hh]

end Plane.BlowupLift
