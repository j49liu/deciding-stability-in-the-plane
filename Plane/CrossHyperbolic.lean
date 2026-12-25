import Plane.CrossCircle

/-! # Transverse derivatives and the linear variational equation -/
noncomputable section
namespace Plane.Cross
open Real Plane.Radial Plane.ODE

theorem transverse {A : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hz : A (r^2) = 0)
    (hd : DifferentiableAt ℝ A (r^2)) (hn : deriv A (r^2) ≠ 0) :
    deriv (line A) r ≠ 0 := by
  have hi := hd.hasDerivAt.comp (h := fun x : ℝ => x^2) r ((hasDerivAt_id' r).pow 2)
  have hu : HasDerivAt (line A) (deriv A (r^2)*(2*r)*r) r := by
    convert! hi.mul (hasDerivAt_id' r) using 1
    simp [hz]
  rw [hu.deriv]
  exact mul_ne_zero (mul_ne_zero hn (by positivity)) hr.ne'

/-- In rotating polar coordinates the transverse variational equation at
an invariant circle of radius r is w' = (line A)'(r) w. -/
def Transverse (A : ℝ → ℝ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → Returns A z →
    let d := deriv (line A) ‖z‖
    d ≠ 0 ∧ ∃ w : ℝ → ℝ, w 0 = 1 ∧ (∀ t, HasDerivAt w (d*w t) t) ∧ w (2*π) ≠ 1

theorem transverse_of_deriv {A : ℝ → ℝ} (hs : ContDiff ℝ 1 A) (hb : Bounded A)
    (hd : ∀ x, 0 < x → A x = 0 → deriv A x ≠ 0) : Transverse A := by
  intro z hz hret
  have hr := (returns_iff hs hb hz).mp hret
  have hp := norm_pos_iff.mpr hz
  let d := deriv (line A) ‖z‖
  have hn : d ≠ 0 := transverse hp hr (hs.differentiable (by simp) _) (hd _ (by positivity) hr)
  exact ⟨hn,fun t => exp (d*t),by simp,fun t => by
    convert! ((hasDerivAt_id' t).const_mul d).exp using 1; unfold d; ring,
      by simp [Real.exp_eq_one_iff,hn,Real.pi_ne_zero]⟩

variable {U : ℕ → ℕ → Prop} {H : Height} (h : Classified U H) (e : ℕ)

include h

theorem transverse_outside : Transverse (outside H e) := by
  apply transverse_of_deriv (outside_smooth h e) (bounded_outside h e)
  intro s _ hs
  have hz := (outside_root h e s).mp hs
  have hd := (((h.smooth e).differentiable (by simp) s).hasDerivAt.sub_const 1)
  have hp := origin_pos h e
  have hg := (((hasDerivAt_id' s).neg.exp.div_const (H e 0 - 1)).neg).mul hd
  change deriv (fun x => -(exp (-x)/(H e 0-1)) * (H e x - 1)) s ≠ 0
  erw [hg.deriv]
  simp [hz,hp.ne',h.simple e s hz]

theorem transverse_inside {σ : ℝ} (hσ : σ ≠ 0) : Transverse (inside H e σ) := by
  apply transverse_of_deriv (inside_C1 h e σ) (bounded_inside h e σ)
  intro s hs hr
  have hz := (inside_root e hσ hs).mp hr
  have hd := (((((h.smooth e).differentiable (by simp) s⁻¹).hasDerivAt.comp s
    (hasDerivAt_inv hs.ne')).sub_const 1).const_mul σ)
  have hp : DifferentiableAt ℝ (fun x : ℝ => expNegInvGlue (x^4)) s :=
    (show ContDiff ℝ 1 expNegInvGlue from expNegInvGlue.contDiff).comp (contDiff_id.pow 4) |>.differentiable (by simp) s
  have he : 0 < expNegInvGlue (s^4) := by simp [expNegInvGlue,not_le.mpr (show 0 < s^4 by positivity)]; positivity
  have hf := hd.mul hp.hasDerivAt
  unfold inside damp
  erw [hf.deriv]
  simp [hz,hσ,he.ne',h.simple e _ hz,hs.ne']

theorem linear_part :
    HasFDerivAt (field (outside H e)) ((-1+Complex.I:ℂ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hs := outside_smooth h e
  have hd : DifferentiableAt ℝ (fun z : ℂ => (outside H e (‖z‖^2) : ℂ)+Complex.I) 0 :=
    ((Complex.ofRealCLM.contDiff.comp (hs.comp (contDiff_norm_sq ℝ))).add
      contDiff_const).differentiable (by simp) _
  convert! hd.hasFDerivAt.mul (hasFDerivAt_id (𝕜 := ℝ) (0:ℂ)) using 1
  ext z
  simp [outside_zero h e]

end Plane.Cross
