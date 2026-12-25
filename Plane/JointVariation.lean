import Plane.JointFamily

/-!
# Variation normal to each joint circle

In the squared-radius coordinate the transverse coefficient can be
read off without choosing a polar angle. On the entire circle the
differential of the squared-radius velocity is a constant multiple of
the differential of the squared radius. We compute this multiple for
the time-rescaled field after time reversal and inversion.
-/

noncomputable section
namespace Plane.Joint
open Evolution Real Escape

def squareRate (F : ℂ → ℂ) (w : ℂ) : ℝ := 2 * inner ℝ w (F w)

theorem squareRate_deriv {γ : ℝ → ℂ} {F : ℂ → ℂ} {t : ℝ}
    (h : HasDerivAt γ (F (γ t)) t) :
    HasDerivAt (fun s => ‖γ s‖^2) (squareRate F (γ t)) t := h.norm_sq

def transverseRate (K : ℝ → ℝ) (s : ℝ) :=
  2*s * exp (-s^2) * exp (-4*s) * deriv K s

def frequency (s : ℝ) := exp (-s^2) * exp (-4*s) * exp (-8*s)

def period (s : ℝ) := 2*π / frequency s

theorem frequency_pos (s : ℝ) : 0 < frequency s := by unfold frequency; positivity
theorem period_pos (s : ℝ) : 0 < period s := div_pos two_pi_pos (frequency_pos _)

private theorem perpendicular (z : ℂ) : inner ℝ z (Complex.I*z) = 0 := by
  change ((Complex.I*z) * (star z)).re = 0
  simp
  ring

private theorem real_form (h r t : ℝ) (z v : ℂ) :
    numerator h r t z v = h • (h^2 • v - r • z) + ((r+h^2)*t) • (Complex.I*z) := by
  simp only [numerator,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem rescaled_formula (K : ℝ → ℝ) (G : ℂ → ℂ) (z : ℂ) :
    let s := ‖z‖^2
    rescaled K G z = exp (-s^2) •
      numerator (K s - 1) (exp (-4*s)) (exp (-8*s)) z (G z) := by
  intro s
  rw [product,smul_smul,← exp_add]
  change exp (-s+(-s^2+s)) • _ = _
  rw [show -s+(-s^2+s) = -s^2 by ring]

theorem rescaled_inner (K : ℝ → ℝ) (G : ℂ → ℂ) (z : ℂ) :
    let s := ‖z‖^2
    let h := K s - 1
    inner ℝ z (rescaled K G z) =
      exp (-s^2) * (h * (h^2 * inner ℝ z (G z) - exp (-4*s) * s)) := by
  simp only [rescaled_formula,real_form,real_inner_smul_right,inner_add_right,
    inner_sub_right,real_inner_self_eq_norm_sq,perpendicular,mul_zero,add_zero]

def factorAt (K : ℝ → ℝ) (G : ℂ → ℂ) (w : ℂ) : ℝ :=
  let z := invPoint w
  let s := ‖z‖^2
  2*(‖w‖^2)^2 * exp (-s^2) *
    ((K s - 1)^2 * inner ℝ z (G z) - exp (-4*s)*s)

theorem rate_formula (K : ℝ → ℝ) (G : ℂ → ℂ) :
    squareRate (invField (rescaled K G)) =
      (fun w : ℂ => K ((‖w‖^2)⁻¹) - 1) * factorAt K G := by
  funext w
  simp only [squareRate,invField_radial,rescaled_inner,Pi.mul_apply,factorAt,invPoint_norm,inv_pow]
  ring

private theorem factorAt_diff {K : ℝ → ℝ} {G : ℂ → ℂ} (hk : Differentiable ℝ K)
    (hg : Differentiable ℝ G) {w : ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℝ (factorAt K G) w := by
  have hi : DifferentiableAt ℝ invPoint w := by
    simp only [show (invPoint : ℂ → ℂ) = fun z => (‖z‖^2)⁻¹ • z from funext invPoint_def]
    exact ((differentiableAt_id.norm_sq ℝ).inv (by simp [hw])).smul differentiableAt_id
  have hs := hi.norm_sq ℝ
  have h₁ := (hk _).comp w hs
  have h₂ := hi.inner ℝ ((hg _).comp w hi)
  have ht : DifferentiableAt ℝ (fun z : ℂ => ‖z‖^2) w := differentiableAt_id.norm_sq ℝ
  exact (((ht.pow 2).const_mul 2).mul ((hs.pow 2).neg.exp)).mul
    ((((h₁.sub_const 1).pow 2).mul h₂).sub (((hs.const_mul (-4)).exp).mul hs))


theorem root_deriv {K : ℝ → ℝ} {G : ℂ → ℂ} (hk : Differentiable ℝ K)
    (hg : Differentiable ℝ G) {w : ℂ} (hw : w ≠ 0) (hr : K (‖invPoint w‖^2) = 1) :
    HasFDerivAt (squareRate (invField (rescaled K G)))
      (transverseRate K (‖invPoint w‖^2) • fderiv ℝ (fun z : ℂ => ‖z‖^2) w) w := by
  let s := (‖w‖^2)⁻¹
  have hs : ‖invPoint w‖^2 = s := by rw [invPoint_norm,inv_pow]
  have h₁ : K s = 1 := hs ▸ hr
  have h₂ := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have ht : DifferentiableAt ℝ (fun z : ℂ => ‖z‖^2) w := differentiableAt_id.norm_sq ℝ
  have hd := (hasDerivAt_inv h₂).comp_hasFDerivAt (f := fun z : ℂ => ‖z‖^2) w ht.hasFDerivAt
  have he := ((hk s).hasDerivAt.comp_hasFDerivAt w hd).sub_const 1
  have hh := he.mul (factorAt_diff hk hg hw).hasFDerivAt
  rw [rate_formula,hs]
  convert! hh using 1
  simp only [Function.comp_apply,show K ((‖w‖^2)⁻¹) = 1 from h₁,sub_self,zero_smul,zero_add,smul_smul]
  have hf : factorAt K G w = 2*(‖w‖^2)^2 * exp (-s^2) * (-(exp (-4*s)*s)) := by
    simp only [factorAt,hs,h₁,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_sub]
  rw [hf]
  congr 1
  unfold transverseRate
  field_simp


theorem on_root {K : ℝ → ℝ} (G : ℂ → ℂ) {w : ℂ} (hw : w ≠ 0)
    (hr : K (‖invPoint w‖^2) = 1) :
    invField (rescaled K G) w = (-frequency (‖invPoint w‖^2)) • (Complex.I*w) := by
  let s := ‖invPoint w‖^2
  have hf : rescaled K G (invPoint w) = frequency s • (Complex.I*invPoint w) := by
    rw [rescaled_formula,real_form,hr]
    simp [s,frequency,mul_assoc]
  have hp : Complex.I*invPoint w = (‖w‖^2)⁻¹ • (Complex.I*w) := by
    rw [invPoint_def,mul_smul_comm]
  have hn := norm_ne_zero_iff.mpr hw
  rw [invField,hf,hp,real_inner_smul_right,real_inner_smul_right,perpendicular]
  simp only [mul_zero,zero_smul,zero_sub,neg_smul,smul_smul]
  change -((‖w‖^2 * (frequency s * (‖w‖^2)⁻¹)) • (Complex.I*w)) = _
  rw [show ‖w‖^2 * (frequency s * (‖w‖^2)⁻¹) = frequency s by field_simp]

def orbit (w : ℂ) (t : ℝ) :=
  Complex.exp (((-frequency (‖invPoint w‖^2) * t : ℝ) : ℂ)*Complex.I) * w

theorem orbit_norm (w : ℂ) (t : ℝ) : ‖orbit w t‖ = ‖w‖ := by
  simp only [orbit,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem orbit_start (w : ℂ) : orbit w 0 = w := by simp [orbit]

theorem orbit_return (w : ℂ) : orbit w (period (‖invPoint w‖^2)) = w := by
  have he (s : ℝ) : -frequency s * period s = -(2*π) := by
    rw [period,neg_mul,mul_div_cancel₀ _ (frequency_pos _).ne']
  rw [orbit,he,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat,neg_mul,Complex.exp_neg,
    Complex.exp_two_pi_mul_I,inv_one,one_mul]

theorem orbit_solution {K : ℝ → ℝ} (G : ℂ → ℂ) {w : ℂ} (hw : w ≠ 0)
    (hr : K (‖invPoint w‖^2) = 1) :
    IsIntegralCurve (orbit w) (fun _ => invField (rescaled K G)) := by
  intro t
  have ht : orbit w t ≠ 0 := norm_pos_iff.mp (by rw [orbit_norm]; exact norm_pos_iff.mpr hw)
  have hn : ‖invPoint (orbit w t)‖^2 = ‖invPoint w‖^2 := by simp only [invPoint_norm,orbit_norm]
  let ω := frequency (‖invPoint w‖^2)
  have hd := (((((hasDerivAt_id' t).const_mul (-ω)).ofReal_comp).mul_const Complex.I).cexp).mul_const w
  convert! hd using 1
  change invField (rescaled K G) (orbit w t) = _
  rw [on_root (K := K) G ht (by rw [hn]; exact hr),hn,Complex.real_smul]
  simp only [orbit,ω,Complex.ofReal_mul,Complex.ofReal_one]
  ring


variable {U V : ℕ → ℕ → Prop} {K : ℕ → ℝ → ℝ} {H : Formula} {i : ℕ} {w : ℂ}

theorem transverse_deriv (hh : BandScore U H) (hk : Cross.Data V K)
    (hw : w ≠ 0) (hr : K i.unpair.2 (‖invPoint w‖^2) = 1) :
    HasFDerivAt (squareRate (jointField H K i))
      (transverseRate (K i.unpair.2) (‖invPoint w‖^2) •
        fderiv ℝ (fun z : ℂ => ‖z‖^2) w) w :=
  root_deriv ((hk.smooth _).differentiable (by simp))
    ((aux_growth hh _).1.differentiable (by simp)) hw hr

theorem transverse_ne (hk : Cross.Classified V K) (hw : w ≠ 0)
    (hr : K i.unpair.2 (‖invPoint w‖^2) = 1) :
    transverseRate (K i.unpair.2) (‖invPoint w‖^2) ≠ 0 := by
  have hp : 0 < ‖invPoint w‖ := by rw [invPoint_norm]; exact inv_pos.mpr (norm_pos_iff.mpr hw)
  exact mul_ne_zero (by positivity) (hk.simple _ _ hr)

/-- Explicit solution of the transverse variational problem for one
period of an actual trajectory of the inverted field. -/
theorem variation (hh : BandScore U H) (hk : Cross.Classified V K)
    (hw : w ≠ 0) (hr : K i.unpair.2 (‖invPoint w‖^2) = 1) :
    let s := ‖invPoint w‖^2
    let d := transverseRate (K i.unpair.2) s
    let T := period s
    0 < T ∧ d ≠ 0 ∧ orbit w 0 = w ∧ orbit w T = w ∧
    IsIntegralCurve (orbit w) (fun _ => jointField H K i) ∧
    (∀ t, HasFDerivAt (squareRate (jointField H K i))
      (d • fderiv ℝ (fun z : ℂ => ‖z‖^2) (orbit w t)) (orbit w t)) ∧
    ∃ v : ℝ → ℝ, v 0 = 1 ∧ (∀ t, HasDerivAt v (d*v t) t) ∧ 0 < v T ∧ v T ≠ 1 := by
  intro s d T
  have hd := transverse_ne hk hw hr
  refine ⟨period_pos _,hd,orbit_start _,orbit_return _,orbit_solution _ hw hr,fun t => ?_,
    fun t => exp (d*t),by simp,fun t => ?_,exp_pos _,?_⟩
  · have ht : orbit w t ≠ 0 := norm_pos_iff.mp (by rw [orbit_norm]; exact norm_pos_iff.mpr hw)
    have hn : ‖invPoint (orbit w t)‖^2 = s := by simp only [s,invPoint_norm,orbit_norm]
    have h := transverse_deriv (i := i) hh hk.toData ht (by rw [hn]; exact hr)
    rw [hn] at h
    exact h
  · convert! ((hasDerivAt_id' t).const_mul d).exp using 1
    ring
  · simp only [ne_eq,exp_eq_one_iff]
    exact mul_ne_zero hd (period_pos _).ne'


def normal (z v : ℂ) := 2 * inner ℝ z v

theorem normal_eq (z v : ℂ) :
    fderiv ℝ (fun x : ℂ => ‖x‖^2) z v = normal z v := by
  simp [normal,two_smul,two_mul]

def Variational (F : ℂ → ℂ) (γ Y : ℝ → ℂ) : Prop :=
  ∀ t, HasDerivAt Y (fderiv ℝ F (γ t) (Y t)) t

theorem rate_projection {F : ℂ → ℂ} {γ Y : ℝ → ℂ} {d : ℝ}
    (hF : Differentiable ℝ F) (hγ : IsIntegralCurve γ (fun _ => F))
    (hY : Variational F γ Y) (t : ℝ)
    (h : HasFDerivAt (squareRate F) (d • fderiv ℝ (fun x : ℂ => ‖x‖^2) (γ t)) (γ t)) :
    HasDerivAt (fun s => normal (γ s) (Y s)) (d * normal (γ t) (Y t)) t := by
  have hv := (((hasFDerivAt_id (𝕜 := ℝ) (γ t)).inner ℝ (hF (γ t)).hasFDerivAt).const_mul 2)
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ => L (Y t)) (h.fderiv.symm.trans hv.fderiv)
  simp only [smul_apply,smul_eq_mul,normal_eq,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,id_eq,fderivInnerCLM_apply] at he
  rw [he,real_inner_comm (F (γ t))]
  exact ((hγ t).inner ℝ (hY t)).const_mul 2

theorem scalar_solution {v : ℝ → ℝ} {d : ℝ} (h : ∀ t, HasDerivAt v (d*v t) t) (t : ℝ) :
    v t = exp (d*t) * v 0 := by
  have hd (x : ℝ) : HasDerivAt (fun y => v y * exp (-(d*y))) 0 x := by
    convert! (h x).fun_mul (((hasDerivAt_id' x).const_mul d).neg.exp) using 1
    ring
  have hh := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  rw [mul_zero,neg_zero,exp_zero,mul_one,exp_neg,← div_eq_mul_inv] at hh
  exact ((div_eq_iff (exp_pos _).ne').mp hh).trans (mul_comm _ _)

/-- Every solution of the Cartesian variational equation projects to
the scalar exponential law. The induced map on the normal line is
multiplication by the positive number displayed below. -/
theorem normal_multiplier (hh : BandScore U H) (hk : Cross.Classified V K)
    (hw : w ≠ 0) (hr : K i.unpair.2 (‖invPoint w‖^2) = 1) :
    let s := ‖invPoint w‖^2
    let T := period s
    let μ := exp (transverseRate (K i.unpair.2) s * T)
    0 < μ ∧ μ ≠ 1 ∧ ∀ Y, Variational (jointField H K i) (orbit w) Y →
      normal w (Y T) = μ * normal w (Y 0) := by
  intro s T μ
  obtain ⟨hp,hd,h₀,hT,ho,hv,_⟩ := variation hh hk hw hr
  refine ⟨exp_pos _,?_,fun Y hY => ?_⟩
  · unfold μ
    simp only [ne_eq,exp_eq_one_iff]
    exact mul_ne_zero hd hp.ne'
  · have hf := (smooth hh hk.toData i).1.differentiable (by simp)
    have h := scalar_solution (fun t => rate_projection hf ho hY t (hv t)) T
    rw [orbit_start,orbit_return] at h
    exact h


private theorem angular_span {z v : ℂ} (hz : z ≠ 0) (hv : inner ℝ z v = 0) :
    (inner ℝ (Complex.I*z) v / ‖z‖^2) • (Complex.I*z) = v := by
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hp : inner ℝ (Complex.I*z) v • (Complex.I*z) = ‖z‖^2 • v := by
    change (v * star (Complex.I*z)).re • (Complex.I*z) = ‖z‖^2 • v
    change (v * star z).re = 0 at hv
    rw [Complex.sq_norm,Complex.normSq_apply]
    apply Complex.ext <;> simp at hv ⊢
    · linear_combination -z.re*hv
    · linear_combination -z.im*hv
  rw [div_eq_inv_mul,mul_smul,hp,inv_smul_smul₀ hn]

private theorem radial_residual {F : ℂ → ℂ} {z : ℂ} {d : ℝ}
    (hF : Differentiable ℝ F) (hp : inner ℝ z (F z) = 0)
    (h : HasFDerivAt (squareRate F) (d • fderiv ℝ (fun x : ℂ => ‖x‖^2) z) z) :
    inner ℝ z (fderiv ℝ F z z - F z - d • z) = 0 := by
  have hv := (((hasFDerivAt_id (𝕜 := ℝ) z).inner ℝ (hF z).hasFDerivAt).const_mul 2)
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ => L z) (h.fderiv.symm.trans hv.fderiv)
  simp only [smul_apply,smul_eq_mul,normal_eq,ContinuousLinearMap.comp_apply,normal,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,id_eq,fderivInnerCLM_apply,hp] at he
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right,hp]
  linarith

/-- A solution of the full Cartesian variational equation with radial
initial condition. The tangential component is obtained by integration. -/
theorem radial_solution {F : ℂ → ℂ} {γ : ℝ → ℂ} {ω d : ℝ} (hω : ω ≠ 0)
    (hF : ContDiff ℝ 1 F) (hγ : IsIntegralCurve γ (fun _ => F))
    (hne : ∀ t, γ t ≠ 0) (hc : ∀ t, F (γ t) = ω • (Complex.I * γ t))
    (h : ∀ t, HasFDerivAt (squareRate F)
       (d • fderiv ℝ (fun x : ℂ => ‖x‖^2) (γ t)) (γ t)) :
    ∃ Y, Variational F γ Y ∧ Y 0 = γ 0 := by
  let R (t : ℝ) := fderiv ℝ F (γ t) (γ t) - F (γ t) - d • γ t
  let a (t : ℝ) := exp (d*t)
  let g (t : ℝ) := a t * ((inner ℝ (Complex.I * γ t) (R t) / ‖γ t‖^2) / ω)
  let b (t : ℝ) := ∫ s in (0:ℝ)..t, g s
  have hf := hF.differentiable (by norm_num)
  have hγ' : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hR : Continuous R := by
    have hd' := hF.continuous_fderiv (by norm_num)
    have hf' := hF.continuous
    unfold R
    fun_prop
  have hg : Continuous g := by
    unfold g a
    fun_prop (disch := intro t; exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hne t)))
  have hb (t : ℝ) : HasDerivAt b (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have ha (t : ℝ) : HasDerivAt a (d*a t) t := by
    convert! ((hasDerivAt_id' t).const_mul d).exp using 1
    unfold a
    ring
  refine ⟨fun t => a t • γ t + b t • F (γ t),fun t => ?_,by simp [a,b]⟩
  have hr : inner ℝ (γ t) (R t) = 0 :=
    radial_residual hf (by rw [hc,real_inner_smul_right,perpendicular,mul_zero]) (h t)
  have he : g t • F (γ t) = a t • R t := by
    unfold g
    rw [hc,mul_smul,← mul_smul _ ω,div_mul_cancel₀ _ hω,angular_span (hne t) hr]
  have hd : HasDerivAt γ (F (γ t)) t := hγ t
  have hu := ((ha t).fun_smul hd).add
    ((hb t).fun_smul ((hf _).hasFDerivAt.comp_hasDerivAt t hd))
  convert! hu using 1
  rw [map_add,map_smul,map_smul,Function.comp_apply,he]
  simp only [R,smul_sub,smul_smul]
  rw [mul_comm d]
  abel


theorem joint_variational_solution (hh : BandScore U H) (hk : Cross.Classified V K)
    (hw : w ≠ 0) (hr : K i.unpair.2 (‖invPoint w‖^2) = 1) :
    ∃ Y, Variational (jointField H K i) (orbit w) Y ∧ Y 0 = w ∧
      normal w (Y (period (‖invPoint w‖^2))) ≠ normal w (Y 0) := by
  obtain ⟨_,_,h₀,_,ho,hv,_⟩ := variation hh hk hw hr
  have hn (t : ℝ) : orbit w t ≠ 0 :=
    norm_pos_iff.mp (by rw [orbit_norm]; exact norm_pos_iff.mpr hw)
  have hc (t : ℝ) : jointField H K i (orbit w t) =
      (-frequency (‖invPoint w‖^2)) • (Complex.I * orbit w t) := by
    have hs : ‖invPoint (orbit w t)‖^2 = ‖invPoint w‖^2 := by simp only [invPoint_norm,orbit_norm]
    rw [jointField,on_root (K := K i.unpair.2) _ (hn t) (by rw [hs]; exact hr),hs]
  obtain ⟨Y,hY,hstart⟩ := radial_solution (neg_ne_zero.mpr (frequency_pos _).ne')
    ((smooth hh hk.toData i).1.of_le (by simp)) ho hn hc hv
  rw [h₀] at hstart
  refine ⟨Y,hY,hstart,?_⟩
  obtain ⟨_,hm,hb⟩ := normal_multiplier hh hk hw hr
  rw [hb Y hY,hstart]
  intro he
  have hp : normal w w ≠ 0 := by
    rw [normal,real_inner_self_eq_norm_sq]
    exact mul_ne_zero two_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))
  exact hm (mul_right_cancel₀ hp (he.trans (one_mul _).symm))

end Plane.Joint
