import Plane.Scale

/-! # Smooth inversion of Gaussian multiples of tempered functions

Writing y = x/‖x‖² turns the differential of inversion at x into
the polynomial operator ‖y‖² I − 2 y ⊗ y. Each successive derivative
is therefore a Gaussian times another function of temperate growth.
-/
noncomputable section
namespace Plane.Escape
open Evolution Filter Function Bornology Topology
open scoped ContDiff
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def J (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ‖z‖^2 • ContinuousLinearMap.id ℝ ℂ -
    (2:ℝ) • (innerSL ℝ z).smulRight z

theorem J_growth : HasTemperateGrowth J := by
  have hi : HasTemperateGrowth (fun z : ℂ => z) :=
    (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth
  exact ((hasTemperateGrowth_norm_sq ℂ).smul (.const _)).sub
    ((HasTemperateGrowth.const (2:ℝ)).smul
      ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ).bilinear_hasTemperateGrowth
        (innerSL ℝ).hasTemperateGrowth hi))

theorem diff_inv {x : ℂ} (hx : x ≠ 0) :
    HasFDerivAt invPoint (J (invPoint x)) x := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) x
  have hd : DifferentiableAt ℝ invPoint x := by
    rw [show (invPoint : ℂ → ℂ) = fun z => (‖z‖^2)⁻¹ • z from funext invPoint_def]
    exact (hi.norm_sq.differentiableAt.inv (by simp [hx])).smul hi.differentiableAt
  convert! hd.hasFDerivAt using 1
  ext u
  let p := fun t : ℝ => x + t • u
  have hp : p 0 = x := by simp [p]
  have hl : HasDerivAt p u 0 := by
    simpa [p] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have hh := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hp.symm).unique
    (invPoint_hasDerivAt (X := fun _ => -u) (by simpa using hl : HasDerivAt p (- -u) 0)
      (by rwa [hp]))
  simp only [hp,invField,inner_neg_right,smul_neg,mul_neg,neg_smul,sub_neg_eq_add] at hh
  rw [hh]
  change ‖invPoint x‖^2 • u - (2:ℝ) • (inner ℝ (invPoint x) u • invPoint x) = _
  module

def nextJet (a : ℂ → F) (y : ℂ) : ℂ →L[ℝ] F :=
  ((fderiv ℝ a y) - (2:ℝ) • (innerSL ℝ y).smulRight (a y)).comp (J y)

theorem next_growth {a : ℂ → F} (ha : HasTemperateGrowth a) :
    HasTemperateGrowth (nextJet a) := by
  have hd : HasTemperateGrowth (fderiv ℝ a) := by
    refine ⟨(contDiff_infty_iff_fderiv.mp ha.1).2,fun n => ?_⟩
    simpa only [norm_iteratedFDeriv_fderiv] using ha.2 (n+1)
  exact (ContinuousLinearMap.compL ℝ ℂ ℂ F).bilinear_hasTemperateGrowth
    (hd.sub ((HasTemperateGrowth.const (2:ℝ)).smul
      ((ContinuousLinearMap.smulRightL ℝ ℂ F).bilinear_hasTemperateGrowth
        (innerSL ℝ).hasTemperateGrowth ha))) J_growth

def Rapid (f : ℂ → F) := f 0 = 0 ∧ ∃ a : ℂ → F, HasTemperateGrowth a ∧
  ∀ x, x ≠ 0 → f x = gauss (invPoint x) • a (invPoint x)

theorem Rapid.zero {f : ℂ → F} (hf : Rapid f) :
    HasFDerivAt (𝕜 := ℝ) f 0 0 := by
  obtain ⟨h0,a,ha,he⟩ := hf
  obtain ⟨k,C,hC,hb⟩ := ha.norm_iteratedFDeriv_le_uniform 0
  have h₀ (z : ℂ) : ‖a z‖ ≤ C*(1+‖z‖)^k := by simpa using hb 0 le_rfl z
  have ht : Tendsto (invPoint : ℂ → ℂ) (𝓝[≠] 0) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [invPoint_norm,comp_def] using
      (tendsto_inv_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℂ)))
  let D (x : ℂ) := ‖x‖⁻¹ * ‖f x‖
  have hd : Tendsto D (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun x => by unfold D; positivity) ?_
      ((gauss_dominates (k+1) C hC).comp ht)
    filter_upwards [self_mem_nhdsWithin] with x hx
    unfold D
    rw [he x hx,norm_smul, Real.norm_of_nonneg (gauss_pos _).le, ← invPoint_norm]
    simp only [Function.comp_apply,pow_succ]
    generalize invPoint x = y
    have hg := gauss_pos y
    calc
      _ ≤ (1+‖y‖) * (gauss y * (C * (1+‖y‖)^k)) := by gcongr; linarith; exact h₀ _
      _ = _ := by ring
  have hc : ContinuousAt D 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simpa [D] using hd
  rw [hasFDerivAt_iff_tendsto]
  simpa [D,h0] using hc.tendsto


theorem Rapid.next {f : ℂ → F} (hf : Rapid f) :
    Differentiable ℝ f ∧ Rapid (fderiv ℝ f) := by
  have hz := hf.zero
  obtain ⟨_,a,ha,he⟩ := hf
  have hd (x : ℂ) (hx : x ≠ 0) :
      HasFDerivAt f (gauss (invPoint x) • nextJet a (invPoint x)) x := by
    have hp := diff_inv hx
    have ha' := ((ha.1.differentiable (by simp) _).hasFDerivAt.comp x hp)
    have ht : HasFDerivAt (fun w => gauss (invPoint w) • a (invPoint w)) _ x :=
      hp.norm_sq.neg.exp.smul ha'
    have heq : f =ᶠ[𝓝 x] fun w => gauss (invPoint w) • a (invPoint w) :=
      (eventually_ne_nhds hx).mono fun w hw => he _ hw
    convert! ht.congr_of_eventuallyEq heq using 1
    ext u
    simp [nextJet,gauss, two_smul]
    module
  exact ⟨fun x => by
    by_cases hx : x = 0
    · exact hx.symm ▸ hz.differentiableAt
    · exact (hd x hx).differentiableAt,
    hz.fderiv, nextJet a,next_growth ha,fun x hx => (hd x hx).fderiv⟩

theorem Rapid.iter {f : ℂ → F} (hf : Rapid f) (n : ℕ) :
    ContDiff ℝ n f ∧ iteratedFDeriv ℝ n f 0 = 0 := by
  induction n generalizing F with
  | zero =>
    exact ⟨by simpa using hf.next.1.continuous,by ext v; simp [hf.1]⟩
  | succ n ih =>
    obtain ⟨hd,h⟩ := hf.next
    obtain ⟨hsm,hz⟩ := ih h
    constructor
    · rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      exact ⟨hd,by simp,hsm⟩
    · rw [← norm_eq_zero,← norm_iteratedFDeriv_fderiv,hz,norm_zero]

theorem Rapid.smooth {f : ℂ → F} (hf : Rapid f) :
    ContDiff ℝ ∞ f ∧ ∀ n, iteratedFDeriv ℝ n f 0 = 0 :=
  ⟨contDiff_infty.mpr fun n => (hf.iter n).1,fun n => (hf.iter n).2⟩

end Plane.Escape
