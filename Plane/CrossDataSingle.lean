import Plane.Multiplier
import Plane.Signs

/-! # The single exponential at inverse squared radius -/
noncomputable section
namespace Plane.Cross
open Plane.Radial Filter Topology Set
open scoped ContDiff

def single (H : Height) (e : ℕ) (σ : ℝ) (s : ℝ) :=
  σ * (H e s⁻¹ - 1) * expNegInvGlue s

theorem single_pos (H : Height) (e : ℕ) (σ : ℝ) {s : ℝ} (hs : 0 < s) :
    single H e σ s = σ * (H e s⁻¹ - 1) * Real.exp (-s⁻¹) := by
  simp [single,expNegInvGlue,hs.not_ge]

namespace Amplitude
open Polynomial
variable {f : ℝ → ℝ}

private theorem limit (hf : Amplitude f) :
    Tendsto (fun x => f x * expNegInvGlue x) (𝓝 0) (𝓝 0) := by
  obtain ⟨p,hp⟩ := hf.majorant
  have hu := expNegInvGlue.tendsto_polynomial_inv_mul_zero (p.comp (X^4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hu.neg) hu ?_ ?_
  all_goals
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hx
    have h : |f x * expNegInvGlue x| ≤ (p.comp (X^4)).eval x⁻¹ * expNegInvGlue x := by
      rw [eval_comp,eval_pow,eval_X,inv_pow,abs_mul,abs_of_nonneg (expNegInvGlue.nonneg _)]
      exact mul_le_mul_of_nonneg_right (hp x hx.le) (expNegInvGlue.nonneg _)
    first | exact (abs_le.mp h).1 | exact (abs_le.mp h).2

private theorem differentiate (hf : Amplitude f) :
    ∃ g, Amplitude g ∧ ∀ x, HasDerivAt (fun u => f u * expNegInvGlue u)
      (g x * expNegInvGlue x) x := by
  obtain ⟨h,hh,hd⟩ := hf.derivative
  refine ⟨_,hh.add (hf.mul (recip.pow 2)),fun x => ?_⟩
  by_cases hx : x = 0
  · subst x
    rw [expNegInvGlue.zero,mul_zero,hasDerivAt_iff_tendsto_slope]
    refine ((hf.mul recip).limit.mono_left inf_le_left).congr fun y => ?_
    simp [slope_def_field,div_eq_mul_inv,mul_right_comm]
  have hg : HasDerivAt expNegInvGlue (x⁻¹^2 * expNegInvGlue x) x := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : ℝ[X]) x
  convert! (hd x hx).fun_mul hg using 1
  ring

theorem smooth_single (hf : Amplitude f) :
    ContDiff ℝ ∞ (fun u => f u * expNegInvGlue u) ∧
      ∀ n : ℕ, iteratedDeriv n (fun u => f u * expNegInvGlue u) 0 = 0 := by
  constructor
  · apply contDiff_all_iff_nat.2 (fun n => ?_) ⊤
    induction n generalizing f with
    | zero =>
      obtain ⟨g,_,hg⟩ := hf.differentiate
      exact contDiff_zero.2 (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt)
    | succ n ih =>
      obtain ⟨g,hg,hd⟩ := hf.differentiate
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 from rfl]
      refine contDiff_succ_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
      rw [funext (fun x => (hd x).deriv)]
      exact ih hg
  intro n
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨g,hg,hd⟩ := hf.differentiate
    rw [iteratedDeriv_succ',funext (fun x => (hd x).deriv)]
    exact ih hg

end Amplitude

variable {U : ℕ → ℕ → Prop} {H : Height} (h : Classified U H) (e : ℕ)
include h

theorem single_smooth (σ : ℝ) :
    ContDiff ℝ ∞ (single H e σ) ∧ ∀ n, iteratedDeriv n (single H e σ) 0 = 0 :=
  ((Amplitude.const σ).mul ((h.formula.inv_amp e).sub (.const 1))).smooth_single

theorem single_C1 (σ : ℝ) : ContDiff ℝ 1 (single H e σ) :=
  (single_smooth h e σ).1.of_le (by simp)

theorem single_bounded (σ : ℝ) : Bounded (single H e σ) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((single_C1 h e σ).continuous.continuousOn (s := Icc 0 1))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun t => σ*(H e t - 1)) (Icc 0 1) from
      (continuous_const.mul ((h.smooth e).continuous.sub continuous_const)).continuousOn)
  refine ⟨max B C,fun x hx => ?_⟩
  rcases le_total x 1 with hu|hu
  · exact le_max_of_le_left (by simpa using hB x ⟨hx,hu⟩)
  have hp : 0 < x := zero_lt_one.trans_le hu
  have hg := hC x⁻¹ ⟨by positivity,inv_le_one_of_one_le₀ hu⟩
  rw [single_pos H e σ hp,abs_mul,abs_of_pos (Real.exp_pos _)]
  rw [Real.norm_eq_abs] at hg
  exact le_max_of_le_right ((mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))).trans hg)

theorem single_transverse {σ : ℝ} (hσ : σ ≠ 0) : Transverse (single H e σ) := by
  apply transverse_of_deriv (single_C1 h e σ) (single_bounded h e σ)
  intro s hs hr
  have he := expNegInvGlue.pos_of_pos hs
  have hz : H e s⁻¹ = 1 := by simpa [single,he.ne',hσ,sub_eq_zero] using hr
  have hd := (((((h.smooth e).differentiable (by simp) s⁻¹).hasDerivAt.comp s
    (hasDerivAt_inv hs.ne')).sub_const 1).const_mul σ)
  have hp : DifferentiableAt ℝ expNegInvGlue s :=
    (show ContDiff ℝ 1 expNegInvGlue from expNegInvGlue.contDiff).differentiable (by simp) s
  have hf := hd.mul hp.hasDerivAt
  unfold single
  erw [hf.deriv]
  simp [hz,hσ,he.ne',h.simple e _ hz,hs.ne']

theorem single_complete (σ : ℝ) (z : ℂ) :
    ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => field (single H e σ)) :=
  complete (single_C1 h e σ) (single_bounded h e σ) _

theorem single_realization {σ : ℝ} (hσ : σ ≠ 0) :
    let F := field (single H e σ)
    ∃ f : Evolution ℂ, ODE.Realizes f F ∧ f.Solves F ∧ f.ForwardComplete ∧
      Cycle.SmallHyperbolic f F ∧ ∀ x, x ≠ 0 → f.Returns x → Cycle.Hyperbolic f F x := by
  obtain ⟨f,hr,hd,hf,hp⟩ := (single_transverse h e hσ).realization
    (single_C1 h e σ) (single_bounded h e σ)
  exact ⟨f,hr,hd,hf,Multiplier.small hp,hp⟩

theorem single_ls : ODE.LS (field (single H e 1)) ↔ Set.Infinite {n | U e n} := by
  rw [← inside_ls h e,stable (single_C1 h e 1),stable (inside_C1 h e 1)]
  have he (s : ℝ) (hs : 0 < s) : single H e 1 s ≤ 0 ↔ inside H e 1 s ≤ 0 := by
    rw [single_pos H e 1 hs,inside,damp_eq _ hs.ne']
    simp [mul_nonpos_iff,(Real.exp_pos _).le,(Real.exp_pos _).not_ge]
  exact forall_congr' fun ε => imp_congr_right fun _ => exists_congr fun s =>
    and_congr_right fun hs => and_congr_right fun _ => he s hs

theorem single_las : ODE.LAS (field (single H e (-1))) ↔ Set.Finite {n | U e n} := by
  rw [← inside_las h e,local_attract (single_C1 h e (-1)),local_attract (inside_C1 h e (-1))]
  have he (s : ℝ) (hs : 0 < s) : single H e (-1) s < 0 ↔ inside H e (-1) s < 0 := by
    rw [single_pos H e (-1) hs,inside,damp_eq _ hs.ne']
    simp [mul_neg_iff,Real.exp_pos,(Real.exp_pos _).not_gt]
  exact exists_congr fun r => and_congr_right fun _ => forall_congr' fun s =>
    imp_congr_right fun hs => imp_congr_right fun _ => he s hs

end Plane.Cross
