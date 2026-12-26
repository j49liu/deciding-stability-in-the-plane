import Plane.BlowupLiftResult

/-! # The test on a regular branch of the exceptional divisor -/
noncomputable section
namespace Plane.BlowupLift
open Filter Set Topology

/-- A positive change of time permits an endpoint at finite lifted time. -/
def Arrives (F : ℂ → ℂ) (d : ℝ) :=
  ∃ z a, Arc F z a ∧ ∀ᶠ t in atTop, 0 < a t ∧ 0 < d * (z t).re

variable {F : ℂ → ℂ} {d : ℝ}

theorem transverse (hF : AnalyticAt ℝ F 0) (hd : d * (F 0).re < 0) : Arrives F d := by
  obtain ⟨q,hq,ε,hε,hsol⟩ := (hF.contDiffAt (n := 1)
    ).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h0 := hsol 0 (by simp [hε])
  let u (t : ℝ) := -Real.exp (-t)
  have ht : Tendsto u atTop (𝓝 0) := by
    simpa [u,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  have hp (t : ℝ) : u t < 0 := neg_neg_of_pos (Real.exp_pos _)
  have hu (t : ℝ) : HasDerivAt u (Real.exp (-t)) t := by
    simpa [u] using! ((hasDerivAt_id' t).neg.exp).neg
  have hx := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h0).const_mul (-d))
  have hg := Transverse.transverse hx (by simp [hq]) (by simp [hq,hd])
  have hv : ∀ᶠ t in atTop, 0 < d * (q (u t)).re := by
    filter_upwards [ht.eventually hg] with t hh
    simpa using hh.1 (hp t)
  refine ⟨q ∘ u,fun t => Real.exp (-t),⟨hF,?_,?_⟩,
    hv.mono fun _ h => ⟨Real.exp_pos _,h⟩⟩
  · simpa only [hq] using h0.continuousAt.tendsto.comp ht
  filter_upwards [hv,ht.eventually (Ioo_mem_nhds
    (sub_lt_self (0:ℝ) hε) (lt_add_of_pos_right (0:ℝ) hε))] with t hh ht
  refine ⟨fun h => ?_,(Real.exp_pos _).ne',by fun_prop,(hsol _ ht).scomp t (hu t)⟩
  change q (u t) = 0 at h
  simp [h] at hh

/-- A nondecreasing positive function on a tail cannot approach zero. -/
private theorem impossible {u w : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, 0 < u t ∧ HasDerivAt u (w t) t ∧ 0 ≤ w t) : False := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp h
  have hm : MonotoneOn u (Ici r) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun t ht => (hr t ht).2.1.continuousAt.continuousWithinAt)
    (fun t ht => (hr t (interior_subset ht)).2.1.hasDerivWithinAt)
    (fun t ht => (hr t (interior_subset ht)).2.2)
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop r).and
    (hu.eventually_lt_const (hr r le_rfl).1)).exists
  exact hs'.not_ge (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs)

/-- A multiplier exp(C y) allows the proof to treat both a transverse
outward field (C = 0) and a field tangent to an invariant branch. -/
theorem Arrives.obstruction (h : Arrives F d) (C : ℝ)
    (hs : ∀ᶠ w in 𝓝 (0:ℂ), 0 < d*w.re → 0 ≤ d * (F w).re + (d*w.re) * (C * (F w).im)) :
    False := by
  obtain ⟨z,a,h,ha⟩ := h
  let W (t : ℝ) := (d*(z t).re) * Real.exp (C*(z t).im)
  let V (t : ℝ) := a t * (d*(F (z t)).re + (d*(z t).re)*(C*(F (z t)).im)) *
    Real.exp (C*(z t).im)
  have ht : Tendsto W atTop (𝓝 0) := by
    simpa [W,Function.comp_def] using (h.re.const_mul d).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (h.im.const_mul C))
  apply impossible (w := V) ht
  filter_upwards [h.regular,ha,h.limit.eventually hs] with t h hh hg
  refine ⟨mul_pos hh.2 (Real.exp_pos _),?_,
    mul_nonneg (mul_nonneg hh.1.le (hg hh.2)) (Real.exp_pos _).le⟩
  have hx := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h.2.2.2).const_mul d
  have hy := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h.2.2.2).const_mul C
  convert! hx.mul hy.exp using 1
  simp [V]
  ring

theorem transverse_iff (hF : AnalyticAt ℝ F 0) (h0 : (F 0).re ≠ 0) (hd : d ≠ 0) :
    Arrives F d ↔ d * (F 0).re < 0 := by
  refine ⟨fun h => ?_,transverse hF⟩
  by_contra! hh
  have hc := Complex.continuous_re.continuousAt.comp hF.continuousAt
  have hp := hh.lt_of_ne (mul_ne_zero hd h0).symm
  apply h.obstruction 0
  filter_upwards [(hc.const_mul d).eventually (lt_mem_nhds hp)] with w hw _
  simpa using hw.le

theorem invariant (hF : AnalyticAt ℝ F 0) (h0 : (F 0).im ≠ 0)
    (hi : ∀ᶠ r : ℝ in 𝓝 0, (F (Complex.mk 0 r)).re = 0) : ¬ Arrives F d := by
  intro h
  let g (z : ℂ) := (F z).re
  have hg : AnalyticAt ℝ g 0 := (Complex.reCLM.analyticAt _).comp hF
  obtain ⟨K,S,hS,hK⟩ := (hg.contDiffAt (n := 1)).exists_lipschitzOnWith
  let C := ((K:ℝ)+1) / (F 0).im
  have hm : (K:ℝ) < C * (F 0).im := by
    rw [show C = _ by rfl,div_mul_cancel₀ _ h0]; exact lt_add_one _
  have hc := Complex.continuous_im.continuousAt.comp hF.continuousAt
  let P (w : ℂ) := Complex.mk 0 w.im
  have hp : Tendsto P (𝓝 (0:ℂ)) (𝓝 0) :=
    (analytic_pair analyticAt_const (Complex.imCLM.analyticAt _)).continuousAt
  apply h.obstruction C
  filter_upwards [hS,hp.eventually_mem hS,(hc.const_mul C).eventually (lt_mem_nhds hm),
    Complex.continuous_im.continuousAt.eventually hi] with w hw hP hC hzero hh
  have hb := lipschitzOnWith_iff_norm_sub_le.mp hK hw hP
  have he : w - P w = (w.re:ℂ) := by apply Complex.ext <;> simp [P]
  rw [show g (P w) = 0 from hzero,sub_zero,he,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs] at hb
  have hl : |d * (F w).re| ≤ d*w.re * (C * (F w).im) := by
    calc
      _ = |d| * |g w| := abs_mul _ _
      _ ≤ |d| * (K * |w.re|) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = d*w.re * (K:ℝ) := by rw [mul_left_comm,← abs_mul,abs_of_pos hh,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hC.le hh.le
  linarith [neg_le_abs (d*(F w).re)]

end Plane.BlowupLift
