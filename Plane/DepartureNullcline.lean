import Plane.DepartureFaces

/-!
# The zero normal eigenvalue

The nullcline is y = ψ(x). The transverse and longitudinal equations
are written using their continuous difference quotients U and A.
The coefficient c is the unit of the restricted longitudinal velocity.
-/

noncomputable section
namespace Plane.Departure
open Complex Filter Topology

namespace Nullcline

variable {F : ℂ → ℂ} {A U p : ℂ → ℝ} {ψ d c : ℝ → ℝ} {m : ℕ} {η : ℝ}

def barrier (ψ : ℝ → ℝ) (m : ℕ) (η : ℝ) (z : ℂ) :=
  (z.im - ψ z.re)^2 - (η*z.re^m)^2

theorem compact (hψ : Continuous ψ) (hη : 0 < η) (m : ℕ) :
    IsCompact (portion (barrier ψ m η) 1) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    hψ.abs.continuousOn
  apply compact_of_bound (by unfold barrier; fun_prop) (M := η+C)
  intro z hz
  have hb : (z.im-ψ z.re)^2 ≤ (η*z.re^m)^2 := sub_nonpos.mp hz.2.2
  have ha := (sq_le_sq.mp hb).trans (by
    rw [abs_of_nonneg (mul_nonneg hη.le (pow_nonneg hz.1 _))]
    exact mul_le_of_le_one_right hη.le (pow_le_one₀ hz.1 hz.2.1) :
    |η*z.re^m| ≤ η)
  have hc : |ψ z.re| ≤ C := hC ⟨_,⟨hz.1,hz.2.1⟩,rfl⟩
  simpa using (abs_add_le (z.im - ψ z.re) (ψ z.re)).trans (add_le_add ha hc)

theorem choose_width (hc : ContinuousAt c 0) (hA : ContinuousAt A 0) (hpos : 0 < c 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ z in 𝓝 (0:ℂ), ∀ v : ℝ, |v| ≤ η → 0 < c z.re + v*A z := by
  have he : ContinuousAt (fun z : ℂ × ℝ => c z.1.re + z.2*A z.1) (0,0) :=
    (hc.comp_of_eq (continuous_re.continuousAt.comp continuousAt_fst) rfl).add
      (continuousAt_snd.mul (hA.comp_of_eq continuousAt_fst rfl))
  have hh := he.eventually (lt_mem_nhds (by simpa using hpos :
    0 < c (0:ℂ).re + 0*A 0))
  obtain ⟨s,hs,t,ht,hsub⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [hs] with z hz
  intro v hv
  apply hsub (show (z,v) ∈ s ×ˢ t from ⟨hz,hε' ?_⟩)
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact hv.trans_lt (half_lt_self hε)

private def rate (U p A : ℂ → ℝ) (c d : ℝ → ℝ) (m : ℕ) (v : ℝ) (z : ℂ) : ℝ :=
  U z - (m:ℝ)*p z - d z.re * z.re * (A z + c z.re/v)

private theorem rate_sign (hU : ContinuousAt U 0) (hp : ContinuousAt p 0)
    (hA : ContinuousAt A 0) (hc : ContinuousAt c 0) (hd : ContinuousAt d 0)
    (h0 : p 0 = 0) (hβ : U 0 ≠ 0) (m : ℕ) (v : ℝ) :
    ∀ᶠ z in 𝓝 (0:ℂ), 0 < U 0 * rate U p A c d m v z := by
  have hr : ContinuousAt (rate U p A c d m v) 0 :=
    (hU.sub (continuousAt_const.mul hp)).sub
      (((hd.comp_of_eq continuous_re.continuousAt rfl).mul continuous_re.continuousAt).mul
        (hA.add ((hc.comp_of_eq continuous_re.continuousAt rfl).div_const _)))
  have h : 0 < U 0 * rate U p A c d m v 0 := by
    simpa [rate,h0] using mul_self_pos.mpr hβ
  exact (continuousAt_const.mul hr).eventually (lt_mem_nhds h)


private theorem barrier_slope {z : ℂ} {v : ℝ}
    (hm : 0 < m) (hx : 0 < z.re) (hv : v ≠ 0)
    (hψ : HasDerivAt ψ (d z.re) z.re)
    (hP : (F z).re = z.re * p z)
    (hQ : (F z).im = (z.im-ψ z.re) * U z)
    (hp : p z = z.re ^ m * c z.re + (z.im-ψ z.re) * A z)
    (hface : z.im-ψ z.re = v*z.re^m) (he : v^2 = η^2) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (barrier ψ m η) L z ∧
      L (F z) = 2 * (v*z.re^m)^2 * rate U p A c d m v z := by
  have hd := imCLM.hasFDerivAt (x := z) |>.sub (hψ.comp_hasFDerivAt z reCLM.hasFDerivAt)
  refine ⟨_,(hd.pow 2).sub (((reCLM.hasFDerivAt.pow m).const_mul η).pow 2),?_⟩
  simp only [sub_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,imCLM_apply,
    reCLM_apply,Function.comp_apply,Pi.sub_apply,hP,hQ,hface,rate]
  have hpow : z.re^(m-1) * z.re = z.re^m := by rw [← pow_succ,Nat.sub_add_cancel hm]
  rw [hface] at hp
  rw [hp,← hpow]
  norm_num
  field_simp
  ring_nf
  rw [← he]
  ring


/-- In the zero-eigenvalue case it suffices that c(0) is positive.
The transverse factor U can have either sign. -/
theorem departure (hf : LocallyLipschitz F) (hz : F 0 = 0) (hm : 0 < m)
    (hψ : Continuous ψ) (hψ0 : ψ 0 = 0) (hψ' : ∀ᶠ x in 𝓝 0, HasDerivAt ψ (d x) x)
    (hA : ContinuousAt A 0) (hU : ContinuousAt U 0) (hp : ContinuousAt p 0)
    (hc : ContinuousAt c 0) (hd : ContinuousAt d 0)
    (h0 : p 0 = 0) (hβ : U 0 ≠ 0) (hc0 : 0 < c 0)
    (hP : ∀ᶠ z in 𝓝 0, (F z).re = z.re * p z)
    (hQ : ∀ᶠ z in 𝓝 0, (F z).im = (z.im-ψ z.re) * U z)
    (hrest : ∀ᶠ z in 𝓝 0, p z = z.re ^ m * c z.re + (z.im-ψ z.re) * A z) :
    Leaves F := by
  obtain ⟨η,hη,hwidth⟩ := choose_width hc hA hc0
  have ht (z : ℂ) (hx : z.re = 0) (hg : barrier ψ m η z ≤ 0) : z = 0 := by
    simp [barrier,hx,hψ0,zero_pow hm.ne'] at hg
    exact Complex.ext hx hg
  have hin (x : ℝ) (hx : 0 < x) : barrier ψ m η ⟨x,ψ x⟩ < 0 := by
    unfold barrier
    simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_sub]
    exact neg_neg_of_pos (by positivity)
  refine of_faces hf hz (by unfold barrier; fun_prop) (compact hψ hη m) ht hψ hψ0 hin hβ ?_
  have hx : Tendsto re (𝓝 (0:ℂ)) (𝓝 0) := continuous_re.continuousAt
  have hr := rate_sign hU hp hA hc hd h0 hβ m
  filter_upwards [hwidth,hx.eventually hψ',hP,hQ,hrest,hr η,hr (-η)]
    with z hw hd' hP' hQ' he hpos hneg
  intro hposx hbar
  let v := (z.im-ψ z.re)/z.re^m
  have hv : z.im-ψ z.re = v*z.re^m := (div_mul_cancel₀ _ (pow_ne_zero _ hposx.ne')).symm
  have hvle : |v| ≤ η := by
    have hl := sq_le_sq.mp (sub_nonpos.mp hbar)
    rw [hv,abs_mul,abs_mul,abs_of_pos hη] at hl
    exact le_of_mul_le_mul_right hl (abs_pos.mpr (pow_ne_zero _ hposx.ne'))
  refine ⟨?_,fun hboundary => ?_⟩
  · rw [hP',he,hv]
    convert! mul_pos hposx (mul_pos (pow_pos hposx m) (hw v hvle)) using 1
    ring
  · have heq : v^2 = η^2 := by
      have heq := sub_eq_zero.mp hboundary
      rw [hv,mul_pow,mul_pow] at heq
      exact mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero _ hposx.ne')) heq
    have hvne : v ≠ 0 := fun h => by
      rw [h,zero_pow (by decide : 2 ≠ 0)] at heq
      exact (sq_pos_of_pos hη).ne heq
    obtain ⟨L,hL,hL'⟩ := barrier_slope hm hposx hvne hd' hP' hQ' he hv heq
    refine ⟨L,hL,?_⟩
    have hh : 0 < U 0 * rate U p A c d m v z := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h|h
      · rwa [h]
      · rwa [h]
    rw [hL',← mul_assoc,mul_comm (U 0),mul_assoc]
    exact mul_pos (by positivity) hh

end Nullcline
end Plane.Departure
