import Plane.Speed

/-!
# Gaussian slowdown of the sine field

The derivatives of every sine formula grow at most polynomially. Multiplying
by a Gaussian therefore gives a bounded derivative on the full plane.
-/

noncomputable section
namespace Plane.Escape
open Filter Topology Bornology Function Metric

def gauss (z : ℂ) := Real.exp (-(‖z‖^2))

theorem gauss_pos (z : ℂ) : 0 < gauss z := Real.exp_pos _

theorem gauss_smooth : ContDiff ℝ 1 gauss := (contDiff_norm_sq ℝ).neg.exp

theorem gauss_continuous : Continuous gauss := gauss_smooth.continuous

private theorem sine_temperate {f : ℕ → Pt → ℝ} (h : Sine f) (e : ℕ) :
    HasTemperateGrowth (f e) := by
  induction h with
  | const => exact .const _
  | param => exact .const _
  | coord i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).hasTemperateGrowth
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | sin _ _ hf => exact Real.hasTemperateGrowth_sin.comp hf

variable {H : Formula} {M : ℕ}

theorem field_temperate (hf : EscapeFamily H M) (K : ℂ ≃L[ℝ] Pt) (e : ℕ) :
    HasTemperateGrowth (fun z => K.symm (field M H e (K z))) := by
  let G (i : Fin 2) (z : ℂ) := field M H e (K z) i
  let v (i : Fin 2) := K.symm (Pi.single i 1)
  have heq : (fun z => K.symm (field M H e (K z))) =
      (fun z => G 0 z • v 0 + G 1 z • v 1) := by
    funext z
    apply K.injective
    simp only [v,map_add,map_smul,K.apply_symm_apply]
    funext i
    fin_cases i <;> simp [G]
  rw [heq]
  have ht (i : Fin 2) : HasTemperateGrowth (G i) :=
    (sine_temperate (hf.formula i) e).comp K.hasTemperateGrowth
  exact ((ht 0).smul (.const (v 0))).add ((ht 1).smul (.const (v 1)))

theorem gauss_dominates (k : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun z : ℂ => gauss z * (C * (1 + ‖z‖)^k)) (cobounded ℂ) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ => ‖z‖^2) (cobounded ℂ) atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_norm_cobounded_atTop
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).const_mul C
  rw [mul_zero] at h
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall fun z => mul_nonneg (gauss_pos _).le (by positivity)
  · filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (2:ℝ))]
      with z hz
    have hle : 1+‖z‖ ≤ ‖z‖^2 := by nlinarith
    simp only [Function.comp_apply,gauss]
    rw [mul_comm (Real.exp _),mul_assoc]
    gcongr

private theorem derivative_estimate {X : ℂ → ℂ} (h : HasTemperateGrowth X) (z : ℂ) :
    ‖fderiv ℝ (fun w => gauss w • X w) z‖ ≤
      gauss z * (‖fderiv ℝ X z‖ + 2*‖z‖*‖X z‖) := by
  have hd := h.1.differentiable (by simp)
  have hf := (gauss_smooth.differentiable one_ne_zero).smul hd
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (gauss_pos z).le (by positivity))
  intro u
  let p := fun t : ℝ => z + t • u
  have hp : p 0 = z := by simp [p]
  have hl : HasDerivAt p u 0 := by
    simpa [p] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z
  have he := ((hf _).hasFDerivAt.comp_hasDerivAt 0 hl).unique
    (hl.norm_sq.neg.exp.smul ((hd _).hasFDerivAt.comp_hasDerivAt 0 hl))
  simp only [Pi.neg_apply,hp] at he
  change (fderiv ℝ (fun w => gauss w • X w) z) u = gauss z • (fderiv ℝ X z) u +
    (gauss z * -(2 * inner ℝ z u)) • X z at he
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_mul,norm_neg,norm_mul,
    Real.norm_of_nonneg (gauss_pos z).le,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ gauss z * (‖fderiv ℝ X z‖ * ‖u‖) +
        gauss z * (2 * (‖z‖ * ‖u‖)) * ‖X z‖ := by
      have hg := gauss_pos z
      gcongr
      · exact ContinuousLinearMap.le_opNorm _ _
      · exact norm_inner_le_norm _ _
    _ = _ := by ring


theorem gauss_jet {X : ℂ → ℂ} (h : HasTemperateGrowth X) :
    Tendsto (fun z => ‖gauss z • X z‖) (cobounded ℂ) (𝓝 0) ∧
    Tendsto (fun z => ‖fderiv ℝ (fun w => gauss w • X w) z‖) (cobounded ℂ) (𝓝 0) := by
  obtain ⟨k,C,hC,hb⟩ := h.norm_iteratedFDeriv_le_uniform 1
  have h₀ (z : ℂ) : ‖X z‖ ≤ C*(1+‖z‖)^k := by simpa using hb 0 (by decide) z
  have h₁ (z : ℂ) : ‖fderiv ℝ X z‖ ≤ C*(1+‖z‖)^k := by
    simpa only [norm_iteratedFDeriv_one] using hb 1 le_rfl z
  constructor
  · refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun z => ?_) (gauss_dominates k C hC)
    rw [norm_smul,Real.norm_of_nonneg (gauss_pos z).le]
    exact mul_le_mul_of_nonneg_left (h₀ z) (gauss_pos z).le
  · refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun z => ?_) (gauss_dominates (k+1) (2*C) (by positivity))
    refine (derivative_estimate h z).trans (mul_le_mul_of_nonneg_left ?_ (gauss_pos z).le)
    refine (add_le_add (h₁ z) (mul_le_mul_of_nonneg_left (h₀ z)
      (by positivity : 0 ≤ 2*‖z‖))).trans ?_
    rw [pow_succ]
    linarith [show 0 ≤ C*(1+‖z‖)^k by positivity]

theorem scale_decay (hf : EscapeFamily H M) (K : ℂ ≃L[ℝ] Pt) (e : ℕ) :
    Tendsto (fun z => ‖scaled K gauss M H e z‖) (cobounded ℂ) (𝓝 0) ∧
    Tendsto (fun z => ‖fderiv ℝ (scaled K gauss M H e) z‖) (cobounded ℂ) (𝓝 0) :=
  gauss_jet (field_temperate hf K e)

theorem gauss_lip {A : ℂ → ℂ} (h : HasTemperateGrowth A) :
    ∃ L : NNReal, LipschitzWith L (fun z => gauss z • A z) := by
  have hs : ContDiff ℝ 1 (fun z => gauss z • A z) :=
    gauss_smooth.smul (h.1.of_le (by simp))
  have ht := (gauss_jet h).2.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨R,_,hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.mp ht
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hs.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨(max C 1).toNNReal,lipschitzWith_of_nnnorm_fderiv_le
    (hs.differentiable one_ne_zero) (fun z => ?_)⟩
  apply NNReal.coe_le_coe.mp
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  by_cases hz : z ∈ closedBall 0 R
  · exact (hC z hz).trans (le_max_left _ _)
  · have h : ‖fderiv ℝ (fun z => gauss z • A z) z‖ < 1 := hR hz
    exact h.le.trans (le_max_right _ _)


theorem scale_forward (hf : EscapeFamily H M) (K : ℂ ≃L[ℝ] Pt) (e : ℕ) :
    ContDiff ℝ 1 (scaled K gauss M H e) ∧ ∃ L : NNReal, LipschitzWith L (scaled K gauss M H e) :=
  ⟨gauss_smooth.smul ((field_temperate hf K e).1.of_le (by simp)),gauss_lip (field_temperate hf K e)⟩

open scoped ContDiff

theorem scale_smooth (hf : EscapeFamily H M) (K : ℂ ≃L[ℝ] Pt) (e : ℕ) :
    ContDiff ℝ ∞ (scaled K gauss M H e) := by
  have hg : ContDiff ℝ ∞ gauss := (contDiff_norm_sq ℝ).neg.exp
  exact hg.smul (field_temperate hf K e).1

theorem scale_jacobian (hf : EscapeFamily H M) (K : ℂ ≃L[ℝ] Pt) (e : ℕ) :
    HasFDerivAt (scaled K gauss M H e) ((-10 : ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hd : HasFDerivAt (field M H e) ((-10 : ℝ) • ContinuousLinearMap.id ℝ Pt) (K 0) :=
    by rw [map_zero]; exact hf.derivative e
  have hc := K.symm.toContinuousLinearMap.hasFDerivAt.comp 0
    (hd.comp 0 K.toContinuousLinearMap.hasFDerivAt)
  have hp := (gauss_smooth.differentiable one_ne_zero 0).hasFDerivAt.smul hc
  convert! hp using 1
  ext z
  simp [field_origin,gauss]

end Plane.Escape
