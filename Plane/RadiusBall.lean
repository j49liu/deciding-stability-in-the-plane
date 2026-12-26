import Plane.RadiusRule

/-! # A uniform holomorphic ball and first derivative bound -/
namespace Plane.RadiusRule

variable {x : Z} {u : ℝ} {k : ℕ} {f : Z → ℂ}

theorem Control.initial (hu : 2 ≤ u) (i : Fin 2) (hy : ‖x i‖ ≤ u^k) :
    Control x u k (fun z => z i) := Control.coord hu i hy

theorem Control.ball (hu : 2 ≤ u) (hf : Control x u k f)
    {w : Z} (hw : ‖w - x‖ < (u^(k+2))⁻¹) :
    AnalyticAt ℂ f w ∧ ‖f w - f x‖ ≤ 1/4 ∧ ‖f w‖ ≤ u^(k+2) ∧
      ‖fderiv ℂ f w‖ ≤ u^(2*k+6) := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have hk : 1 ≤ u^k := one_le_pow₀ hu₁
  have h4 : 4 * u^k ≤ u^(k+2) := by
    rw [pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hq : u^k * (u^(k+2))⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsmall {y : Z} (hy : ‖y - x‖ < 2 * (u^(k+2))⁻¹) :
      AnalyticAt ℂ f y ∧ ‖f y - f x‖ ≤ u^k * ‖y - x‖ := by
    refine hf.2 y (hy.trans_le ?_)
    rw [← div_eq_mul_inv,← one_div (u^k),div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨ha,hb⟩ := hsmall (y := w) (by linarith [norm_nonneg (w-x)])
  have hs := hb.trans ((mul_le_mul_of_nonneg_left hw.le (by positivity)).trans hq)
  refine ⟨ha,hs,by linarith [norm_le_norm_sub_add (f w) (f x),hf.1],?_⟩
  have hnear (y : Z) (hy : y ∈ Metric.ball w ((u^(k+2))⁻¹)) :
      ‖y - x‖ < 2 * (u^(k+2))⁻¹ := by
    rw [Metric.mem_ball,dist_eq_norm] at hy
    linarith [norm_sub_le_norm_sub_add_norm_sub y w x]
  have hd : DifferentiableOn ℂ f (Metric.ball w ((u^(k+2))⁻¹)) :=
    fun y hy => (hsmall (hnear y hy)).1.differentiableAt.differentiableWithinAt
  refine le_trans (Complex.norm_fderiv_le_div_of_mapsTo_ball hd (R₂ := 1)
    ?_ (by positivity)) ?_
  · intro y hy
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hy' := hnear y hy
    have hb' := (hsmall hy').2.trans (mul_le_mul_of_nonneg_left hy'.le (by positivity))
    refine (norm_sub_le_norm_sub_add_norm_sub (f y) (f x) (f w)).trans ?_
    rw [norm_sub_rev (f x)]
    linarith
  · rw [one_div,inv_inv]
    exact pow_le_pow_right₀ hu₁ (by omega)

end Plane.RadiusRule
