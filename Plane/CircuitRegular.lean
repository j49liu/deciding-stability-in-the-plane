import Plane.CircuitEdge

/-! # Analytic transitions between regular sections -/
noncomputable section
namespace Plane.Foliate.Circuit
open Euler.Net AlgebraicSeries Resolve Filter Topology Set Real BlowupLift BlowupJet
namespace Edge
variable {α : Type*} {C : Labels α} {z : P → ℝ} {L : ℂ → ℝ} {i : Bool}

theorem segment {D : P → Prop} (hd : ∀ᶠ p in 𝓝 0, D p) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, D (x,r*t) := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hd
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with r hr
  filter_upwards [Ioo_mem_nhdsGT hδ] with x hx t ht
  apply h
  rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_mul,abs_of_pos hx.1,abs_of_nonneg ht.1]
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hr
  exact max_lt hx.2 ((mul_le_of_le_one_right (abs_nonneg _) ht.2).trans_lt hr)

def coord (z : P → ℝ) (r x : ℝ) := x * exp (z (x,r))

theorem tag (hc : Admissible C) {r : ℝ} (hz : AnalyticAt ℝ z (0,r)) :
    C.tag (fun x => L (path z i x r)) = X C L i r := by
  have ha : AnalyticAt ℝ (fun x => exp (z (x,r))) (0:ℝ) :=
    (hz.comp_of_eq (f := fun x => (x,r)) (analyticAt_id.prod analyticAt_const) rfl).rexp
  apply hc.analytic (fun x => L ⟨sign i*x,r⟩) (p := coord z r)
  · exact analyticAt_id.mul ha
  · simp [coord]
  have he := (hasDerivAt_id' (0:ℝ)).mul ha.differentiableAt.hasDerivAt
  exact lt_of_lt_of_eq (by simp [exp_pos]) he.deriv.symm

end Edge
open Edge
variable {α : Type*} {C : Labels α}

theorem regular (hc : Admissible C) : RegularLaw C := by
  intro A F L i j hf hi hy h
  obtain ⟨z,hz,hx,hd⟩ := chart hf hi hy i
  obtain ⟨U,hu,hh⟩ := h
  have hm : ∀ᶠ p in 𝓝 (0:P), path z i p.1 p.2 ∈ U :=
    (path_near hz i).eventually (eventually_mem_set.mpr hu)
  have ha : ∀ᶠ r in 𝓝 (0:ℝ), AnalyticAt ℝ z (0,r) :=
    (show Tendsto (fun r : ℝ => ((0:ℝ),r)) (𝓝 0) (𝓝 0) from
      tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz.eventually_analyticAt
  refine ⟨X C L i 0,?_,by simp⟩
  filter_upwards [((segment (hm.and hd)).and ha).filter_mono nhdsWithin_le_nhds]
    with r hr _
  rw [← tag (L := L) (i := i) hc hr.2]
  symm
  apply hc.congr
  filter_upwards [hr.1,hx.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with x ht h0 hp
  rw [← h0]
  suffices L (path z i x (r*0)) = L (path z i x (r*1)) by simpa
  apply hh (fun t => path z i x (r*t))
  intro t ht'
  obtain ⟨hw,hp'⟩ := ht t ht'
  refine ⟨hw,⟨scale_pos i (mul_pos hp (exp_pos _)),by simp⟩,?_⟩
  refine ⟨r * (complexify F (path z i x (r*t))).im⁻¹,?_⟩
  have hu := hp'.scomp t ((hasDerivAt_id' t).const_mul r)
  simpa only [Function.comp_def,mul_one,smul_smul] using hu

end Plane.Foliate.Circuit
