import Plane.CircuitCut

/-! # Orientation at the slit and time along its neighboring sections -/
noncomputable section
namespace Plane.Foliate.Circuit
open Euler.Net AlgebraicSeries Resolve Filter Topology Set BlowupJet BlowupLift Edge
variable {V : ℂ → ℂ} {F : Pt → Pt} {A : Jet} {c : ℝ} {m : ℕ} {v : ℂ}

theorem Radial.project (h : Radial v c) (x : ℝ) :
    Chart.project ⟨false,c⟩ ⟨x,0⟩ = Slit.pt v (v.re⁻¹*x) := by
  rw [h.coord,inv_mul_eq_div,div_mul_cancel₀ _ h.pos.ne']
  change Complex.mk x (x*(0+c)) = _
  rw [zero_add]

theorem Cut.speed (h : Cut V c m A F) (hv : Radial v c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < Cycle.speed V v (Slit.pt v r) := by
  let w := fun r : ℝ => Complex.mk (r*v.re) 0
  have ht : Tendsto w (𝓝 0) (𝓝 0) := by
    have hw : AnalyticAt ℝ w 0 :=
      analytic_pair (analyticAt_id.mul analyticAt_const) analyticAt_const
    simpa only [show w 0 = 0 by simp [w,Complex.ext_iff]] using hw.continuousAt.tendsto
  filter_upwards [(ht.eventually h.near).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr hp
  have hw : 0 < (w r).re := mul_pos hp hv.pos
  have he : 0 < (Chart.adj ⟨false,c⟩ V (w r)).im := by
    rw [hr.2.2,Complex.smul_im,smul_eq_mul]
    exact mul_pos (pow_pos hw _) hr.1
  change 0 < (V (BlowupLift.horizontal c (w r))).im -
    (0+c)*(V (BlowupLift.horizontal c (w r))).re at he
  have hx : BlowupLift.horizontal c (w r) = Slit.pt v r := by
    rw [hv.coord]
    change Complex.mk _ (_ * (0+c)) = _
    rw [zero_add]
  rw [zero_add,hx] at he
  simp only [Cycle.speed,Complex.mul_im,Complex.conj_re,Complex.conj_im,hv.slope]
  linarith only [mul_pos he hv.pos]

def rate (F : Pt → Pt) (m : ℕ) (w : ℂ) :=
  (complexify F w).im⁻¹ / w.re ^ m * w.re

theorem lift_time {q : ℝ → ℂ} {t b : ℝ}
    (h : HasDerivAt q ((b * (complexify F (q t)).im⁻¹) • complexify F (q t)) t)
    (hx : 0 < (q t).re) (hy : 0 < (complexify F (q t)).im)
    (hc : ContinuousAt (complexify F) (q t))
    (he : Chart.adj ⟨false,c⟩ V (q t) = (q t).re ^ m • complexify F (q t)) :
    ContinuousAt (fun u => rate F m (q u)) t ∧ 0 < rate F m (q t) ∧
      HasDerivAt (Chart.project ⟨false,c⟩ ∘ q)
        ((b * rate F m (q t)) • V (Chart.project ⟨false,c⟩ (q t))) t := by
  have hu := Complex.continuous_re.continuousAt.comp h.continuousAt
  refine ⟨(((Complex.continuous_im.continuousAt.comp (hc.comp h.continuousAt)).inv₀
    hy.ne').div (hu.pow m) (pow_ne_zero _ hx.ne')).mul hu,
    mul_pos (div_pos (inv_pos.mpr hy) (pow_pos hx _)) hx,?_⟩
  unfold rate
  rw [← mul_assoc,← mul_div_assoc]
  apply Chart.project_deriv (p := ⟨false,c⟩)
  rw [he,← mul_smul,div_mul_cancel₀ _ (pow_ne_zero _ hx.ne')]
  exact h

end Plane.Foliate.Circuit
