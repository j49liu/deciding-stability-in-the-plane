import Plane.DivideReduce

/-!
# Choosing coordinates for real analytic division

A nonzero value in an analytic ball gives a line of finite order by
the identity theorem. Rotate and scale so that it is the second axis.
-/

noncomputable section
namespace Plane.Divide
open Complex Set Metric Filter Topology

def plane (v : ℂ) (z : ℝ × ℝ) : ℂ := (z.2 + z.1 * I) * v
def coords (v z : ℂ) : ℝ × ℝ := ((z/v).im, (z/v).re)

@[simp] theorem plane_zero (v : ℂ) : plane v (0,0) = 0 := by simp [plane]
@[simp] theorem coords_zero (v : ℂ) : coords v 0 = (0,0) := by simp [coords]

theorem plane_coords {v : ℂ} (hv : v ≠ 0) (z : ℂ) : plane v (coords v z) = z := by
  simp [plane,coords,re_add_im,div_mul_cancel₀ _ hv]

theorem plane_analytic (v : ℂ) : AnalyticAt ℝ (plane v) (0,0) :=
  (((Complex.ofRealCLM.analyticAt _).comp analyticAt_snd).add
    (((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst).mul analyticAt_const)).mul
      analyticAt_const

theorem coords_analytic (v : ℂ) : AnalyticAt ℝ (coords v) 0 := by
  have h : AnalyticAt ℝ (fun z : ℂ => z/v) 0 := by
    simp_rw [div_eq_mul_inv]
    exact analyticAt_id.mul analyticAt_const
  exact ((imCLM.analyticAt _).comp h).prod ((reCLM.analyticAt _).comp h)

theorem line {F : ℂ → ℂ} (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : ¬ F =ᶠ[𝓝 0] 0) :
    ∃ v : ℂ, v ≠ 0 ∧ ¬ (fun t => F (plane v (0,t))) =ᶠ[𝓝 0] 0 := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  have hv : ∃ v : ℂ, ‖v‖ < δ ∧ F v ≠ 0 := by
    by_contra! hh
    exact hn (Metric.eventually_nhds_iff.mpr ⟨δ,hδ,fun z hz => hh z (by simpa using hz)⟩)
  obtain ⟨v,hv,hv'⟩ := hv
  refine ⟨v,fun he => hv' (he.symm ▸ hz),fun he => hv' ?_⟩
  have hp : AnalyticOnNhd ℝ (fun t => F (plane v (0,t))) (Icc (0:ℝ) 1) := by
    intro t ht
    have ht' : dist (plane v (0,t)) 0 < δ := by
      simp only [plane,ofReal_zero,zero_mul,add_zero,dist_zero_right,norm_mul,norm_real,
        Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
    have hl : AnalyticAt ℝ (fun s => plane v (0,s)) t := by
      simp only [plane,ofReal_zero,zero_mul,add_zero]
      exact (ofRealCLM.analyticAt _).mul analyticAt_const
    exact (h ht').comp (f := fun s => plane v (0,s)) hl
  have he' := hp.eqOn_of_preconnected_of_eventuallyEq (g := 0)
    (fun _ _ => analyticAt_const) isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) he
    (right_mem_Icc.mpr zero_le_one)
  simpa [plane] using he'

end Plane.Divide
