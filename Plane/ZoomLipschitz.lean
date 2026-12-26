import Plane.Zoom

/-! # A common derivative bound after the double exponential time change -/
noncomputable section
namespace Plane.Escape.Zoom
open Filter Topology Bornology Metric Evolution

variable {H : Formula} {M : ℕ}

theorem raw_zero (h : EscapeFamily H M) (d e : ℕ) : raw H M d e 0 = 0 := by
  simp [raw,(h.unique_zero e 0).mpr rfl]

theorem source_zero (h : EscapeFamily H M) (d e : ℕ) : source H M d e 0 = 0 := by
  rw [source_eq,raw_zero h,smul_zero,smul_zero]

theorem brake_analytic (z : ℂ) : AnalyticAt ℝ brakeSpeed z :=
  (analyticAt_const.sub (norm_analytic z).rexp).rexp

theorem speed_analytic (M : ℕ) (z : ℂ) : AnalyticAt ℝ (speed M) z :=
  analyticAt_const.mul (brake_analytic z)

private theorem speed_le (z : ℂ) :
    brakeSpeed z * Real.exp (‖z‖^2) ≤ gauss z * (2 * Real.exp 1) := by
  have h := DoubleExp.term_bound 2 (‖z‖^2)
  rw [DoubleExp.term,Real.norm_of_nonneg (Real.exp_pos _).le] at h
  norm_num [Nat.factorial] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
    (Real.exp_pos 1).le) (gauss_pos z).le)
  unfold brakeSpeed gauss
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  apply le_of_eq
  congr 1
  ring

private theorem damped_derivative {X : ℂ → ℂ} (hd : Differentiable ℝ X) (z : ℂ) :
    ‖fderiv ℝ (fun w => brakeSpeed w • X w) z‖ ≤
      gauss z * (2 * Real.exp 1) * (‖fderiv ℝ X z‖ + 2*‖z‖*‖X z‖) := by
  have hf : Differentiable ℝ (fun w => brakeSpeed w • X w) := fun w =>
    (brake_analytic w).differentiableAt.smul (hd w)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (mul_nonneg (gauss_pos z).le (by positivity)) (by positivity))
  intro u
  let p := fun t : ℝ => z + t • u
  have hp : p 0 = z := by simp [p]
  have hl : HasDerivAt p u 0 := by
    simpa [p] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z
  have he := ((hf _).hasFDerivAt.comp_hasDerivAt 0 hl).unique
    ((hl.norm_sq.exp.const_sub 1).exp.smul ((hd _).hasFDerivAt.comp_hasDerivAt 0 hl))
  simp only [hp] at he
  change (fderiv ℝ (fun w => brakeSpeed w • X w) z) u =
    brakeSpeed z • (fderiv ℝ X z) u +
    (brakeSpeed z * -(Real.exp (‖z‖^2) * (2 * inner ℝ z u))) • X z at he
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hp : 0 ≤ brakeSpeed z := (Real.exp_pos _).le
  have hb : brakeSpeed z ≤ gauss z * (2 * Real.exp 1) :=
    (le_mul_of_one_le_right hp (Real.one_le_exp (by positivity))).trans (speed_le z)
  rw [norm_smul,norm_smul,norm_mul,norm_neg,norm_mul,norm_mul,
    Real.norm_of_nonneg hp,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← mul_assoc (brakeSpeed z) (Real.exp _)]
  calc
    _ ≤ gauss z * (2*Real.exp 1) * (‖fderiv ℝ X z‖ * ‖u‖) +
        gauss z * (2*Real.exp 1) * (2 * (‖z‖ * ‖u‖)) * ‖X z‖ := by
      have hg := gauss_pos z
      exact add_le_add (mul_le_mul hb (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        (by positivity)) (mul_le_mul_of_nonneg_right
          (mul_le_mul (speed_le z) (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
            (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity)) (norm_nonneg _))
    _ = _ := by ring

private theorem uniform_gauss (k : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ L : NNReal, ∀ z : ℂ, gauss z * (C * (1+‖z‖)^k) ≤ L := by
  let f (z : ℂ) := gauss z * (C * (1+‖z‖)^k)
  have hc : Continuous f := gauss_continuous.mul (by fun_prop)
  have h := (gauss_dominates k C hC).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨R,_,hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.mp h
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨(max B 1).toNNReal,fun z => le_trans ?_ (Real.le_coe_toNNReal _)⟩
  by_cases hz : z ∈ closedBall (0:ℂ) R
  · exact ((le_abs_self (f z)).trans (hB z hz)).trans (le_max_left ..)
  exact (show f z < 1 from hR hz).le.trans (le_max_right ..)

theorem uniform_lip (h : EscapeFamily H M) {d k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ e z, ‖fderiv ℝ (raw H M d e) z‖ ≤ C * (1+‖z‖)^k) :
    ∃ L : NNReal, ∀ e, LipschitzWith L (source H M d e) := by
  obtain ⟨L,hL⟩ := uniform_gauss (k+2) (2 * Real.exp 1 * (3*C)) (by positivity)
  refine ⟨(2:NNReal)^M * L,fun e => ?_⟩
  suffices hL' : LipschitzWith L (fun z => brakeSpeed z • raw H M d e z) by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [source_eq,source_eq,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
      NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hL'.dist_le_mul x y)
      (by positivity)
  have hd : Differentiable ℝ (raw H M d e) :=
    (field_temperate h (chart d e) e).1.differentiable (by simp)
  refine lipschitzWith_of_nnnorm_fderiv_le
    (fun z => (brake_analytic z).differentiableAt.smul (hd z)) (fun z => ?_)
  have hz : ‖raw H M d e z‖ ≤ C * (1+‖z‖)^k * ‖z‖ := by
    have hv (x : ℂ) (hx : x ∈ closedBall (0:ℂ) ‖z‖) :
        ‖fderiv ℝ (raw H M d e) x‖ ≤ C * (1+‖z‖)^k := by
      refine (hb e x).trans ?_
      have hh := mem_closedBall_zero_iff.mp hx
      gcongr
    have ht := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hd x) hv (mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
    simpa [raw_zero h] using ht
  apply NNReal.coe_le_coe.mp
  refine (damped_derivative hd z).trans (le_trans ?_ (hL z))
  have hg := gauss_pos z
  rw [mul_assoc (gauss z),mul_assoc (2*Real.exp 1)]
  apply mul_le_mul_of_nonneg_left _ hg.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (add_le_add (hb e z) (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*‖z‖))).trans ?_
  rw [pow_add]
  have hv : 1 + 2 * ‖z‖^2 ≤ 3 * (1+‖z‖)^2 := by nlinarith [norm_nonneg z]
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ C * (1+‖z‖)^k by positivity)]

end Plane.Escape.Zoom
