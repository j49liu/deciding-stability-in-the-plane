import Plane.BlowupLiftPolar
import Plane.BlowupLiftGraph

/-! # Convergence of a bounded polar angle near an analytic singularity -/
noncomputable section
namespace Plane.BlowupLift
open Filter Topology Set

variable {z : ℝ → ℂ} {F : ℂ → ℂ} {a u : ℝ → ℝ}

private theorem speed_sign {v : ℝ → ℝ} (h : Arc F z a)
    (hs : (∀ᶠ t in atTop, 0 < v t) ∨ (∀ᶠ t in atTop, v t < 0)) :
    (∀ᶠ t in atTop, 0 < a t * v t / ‖z t‖^2) ∨
      (∀ᶠ t in atTop, a t * v t / ‖z t‖^2 < 0) := by
  have ha := strict (u := a) (h.regular.mono fun _ h => h.2.2.1)
    (h.regular.mono fun _ h => h.2.1)
  have hp := h.regular.mono fun _ h => sq_pos_of_pos (norm_pos_iff.mpr h.1)
  rcases ha with ha|ha <;> rcases hs with hs|hs
  · exact .inl ((ha.and (hs.and hp)).mono fun _ h => div_pos (mul_pos h.1 h.2.1) h.2.2)
  · exact .inr ((ha.and (hs.and hp)).mono fun _ h =>
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.1 h.2.1) h.2.2)
  · exact .inr ((ha.and (hs.and hp)).mono fun _ h =>
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h.1 h.2.1) h.2.2)
  · exact .inl ((ha.and (hs.and hp)).mono fun _ h =>
      div_pos (mul_pos_of_neg_of_neg h.1 h.2.1) h.2.2)

theorem Arc.angle_sign (h : Arc F z a) (hu : Polar z u) (c : ℝ) :
    FixedSign (fun t => u t - c) := by
  let R (r : ℝ) := (r:ℂ) * unit c
  have hr : AnalyticAt ℝ R 0 := (Complex.ofRealCLM.analyticAt _).mul analyticAt_const
  have h0 : R 0 = 0 := by simp [R]
  have ha := analytic_angular h.analytic
  have hd := (h.polar_deriv hu).mono fun _ h => h.sub_const c
  have ht : Tendsto (fun t => ‖z t‖) atTop (𝓝 0) := by simpa using h.limit.norm
  have hf := analytic_sign ((show AnalyticAt ℝ (angular F) (R 0) by rwa [h0]).comp hr)
    ht (h.cont.mono fun _ h => h.norm) (h.regular.mono fun _ h => norm_ne_zero_iff.mpr h.1)
  rcases hf with hf|hf
  · obtain ⟨K,S,hS,hK⟩ := (ha.contDiffAt (n := 1)).exists_lipschitzOnWith
    have hR : Tendsto (fun t => R ‖z t‖) atTop (𝓝 0) := h0 ▸ hr.continuousAt.tendsto.comp ht
    apply fixed_of_bound hd (a := fun t => ‖a t‖ * ((K:ℝ)*‖z t‖) / ‖z t‖^2)
    · filter_upwards [h.regular,h.cont] with t hh hc
      exact (hh.2.2.1.norm.mul (continuousAt_const.mul hc.norm)).div (hc.norm.pow _)
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hh.1))
    filter_upwards [hf,hu,h.limit.eventually_mem hS,hR.eventually_mem hS] with t hzero hp hx hy
    have hh := lipschitzOnWith_iff_norm_sub_le.mp hK hx hy
    rw [show angular F (R ‖z t‖) = 0 from hzero, sub_zero] at hh
    have he : z t - R ‖z t‖ = (‖z t‖ : ℂ) * (unit (u t) - unit c) :=
      by rw [mul_sub,← hp.2]
    rw [he,norm_mul,Complex.norm_real,norm_norm] at hh
    rw [norm_div,norm_mul,norm_pow,norm_norm,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (unit_dist _ _) (norm_nonneg _)) (by positivity)))
      (norm_nonneg _)
  have hv := speed_sign h hf
  have he : ∀ᶠ t in atTop, u t - c = 0 → angular F (z t) = angular F (R ‖z t‖) := by
    filter_upwards [hu] with t ht hh
    exact congrArg _ (ht.2.trans (by rw [sub_eq_zero.mp hh]))
  apply fixed_of_crossings hd
  rcases hv with hv|hv
  · left; filter_upwards [hv,he] with t ht he hh
    rw [he hh]; exact ht
  · right; filter_upwards [hv,he] with t ht he hh
    rw [he hh]; exact ht

/-- The bounded-angle lemma also holds for a continuous nonzero time
multiplier, even if that multiplier tends to zero or is unbounded. -/
theorem Arc.bounded_angle (h : Arc F z a) (hu : Polar z u)
    {M : ℝ} (hb : ∀ᶠ t in atTop, |u t| ≤ M) : ∃ c, Tendsto u atTop (𝓝 c) := by
  have hm : ∀ᶠ t in atTop, u t ∈ Icc (-M) M := hb.mono fun _ h => abs_le.mp h
  obtain ⟨v,_,hv⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently hm.frequently
  refine ⟨v,isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hm ?_⟩
  have lt (x y : ℝ) (hx : MapClusterPt x atTop u) (hy : MapClusterPt y atTop u)
      (hl : x < y) : False := by
    obtain ⟨c,hc,hc'⟩ := exists_between hl
    have hx' : ∃ᶠ t in atTop, u t < c := hx.frequently (gt_mem_nhds hc)
    have hy' : ∃ᶠ t in atTop, c < u t := hy.frequently (lt_mem_nhds hc')
    rcases h.angle_sign hu c with hh|hh|hh
    · exact hx' (hh.mono fun _ h => (sub_eq_zero.mp h).ge.not_gt)
    · exact hx' (hh.mono fun _ h => (sub_pos.mp h).not_gt)
    · exact hy' (hh.mono fun _ h => (sub_neg.mp h).not_gt)
  intro x _ hx
  exact le_antisymm (le_of_not_gt (lt v x hv hx)) (le_of_not_gt (lt x v hx hv))

end Plane.BlowupLift
