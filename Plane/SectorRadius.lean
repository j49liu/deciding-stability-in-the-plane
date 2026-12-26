import Plane.SectorContact

/-! # Radial velocities on analytic arms and transverse rays -/

noncomputable section
namespace Plane.Sector
open Filter Topology Set

variable {γ : ℝ → ℂ} {B : ℂ → ℂ} {s : ℝ}

/-- The derivative of squared radius cannot vanish on a sequence approaching
the vertex of a nonconstant analytic arm. -/
theorem branch_radial (ha : AnalyticAt ℝ γ 0) (hz : γ 0 = 0)
    (hn : ¬ γ =ᶠ[𝓝 0] 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 → inner ℝ (γ s) (deriv γ s) ≠ 0 := by
  have hsq : AnalyticAt ℝ (fun t => ‖γ t‖^2) 0 := by
    have hr := (Complex.reCLM.analyticAt _).comp ha
    have hi := (Complex.imCLM.analyticAt _).comp ha
    simp only [Complex.sq_norm, Complex.normSq_apply]
    exact (hr.mul hr).add (hi.mul hi)
  rcases hsq.deriv.eventually_eq_zero_or_eventually_ne_zero with h|h
  · obtain ⟨r,hr,hg⟩ := Metric.eventually_nhds_iff.mp (hsq.eventually_analyticAt.and h)
    apply False.elim
    apply hn
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
    have he : ‖γ t‖^2 = ‖γ 0‖^2 :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero
        (convex_ball _ _).isPreconnected
        (fun x hx => (hg hx).1.differentiableAt.differentiableWithinAt)
        (fun x hx => (hg hx).2) ht (Metric.mem_ball_self hr)
    simpa [hz] using he
  filter_upwards [ha.eventually_analyticAt, eventually_nhdsWithin_iff.mp h] with t ht he hn heq
  apply he hn
  rw [ht.differentiableAt.hasDerivAt.norm_sq.deriv, heq, mul_zero]

private theorem parallel_radial {z v w : ℂ}
    (hv : inner ℝ z v ≠ 0) (hw : w ≠ 0) (hd : normalCLM v w = 0) :
    inner ℝ z w ≠ 0 := by
  intro he
  rw [normal_det] at hd
  apply hw
  apply Complex.ext
  · rw [Complex.zero_re]
    apply (mul_eq_zero.mp (show inner ℝ z v * w.re = 0 from ?_)).resolve_left hv
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im] at he ⊢
    linear_combination v.re * he - z.im * hd
  · rw [Complex.zero_im]
    apply (mul_eq_zero.mp (show inner ℝ z v * w.im = 0 from ?_)).resolve_left hv
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im] at he ⊢
    linear_combination v.im * he + z.re * hd

theorem contact_radial (hc : contact γ B s = 0) (hb : B (γ s) ≠ 0)
    (hr : inner ℝ (γ s) (deriv γ s) ≠ 0) :
    inner ℝ (γ s) (B (γ s)) ≠ 0 :=
  parallel_radial hr hb hc

variable {X : ℂ → ℂ} {z v : ℂ} {n : ℕ}

/-- Taylor division on a line gives a strictly positive product of the radial
velocity and the radial component of the leading derivative. -/
theorem leading_radial_pos
    (ha : AnalyticAt ℝ (fun t : ℝ => X (z + t • v)) 0)
    (hl : ∀ i < n, iteratedDeriv i (fun t : ℝ => X (z + t • v)) 0 = 0)
    (hn : inner ℝ z (iteratedDeriv n (fun t : ℝ => X (z + t • v)) 0) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < inner ℝ (z + t • v) (X (z + t • v)) *
      inner ℝ z (iteratedDeriv n (fun t : ℝ => X (z + t • v)) 0) := by
  let f := fun t : ℝ => X (z + t • v)
  let w := iteratedDeriv n f 0
  change inner ℝ z w ≠ 0 at hn
  obtain ⟨F,hF,he⟩ := ha.exists_eventuallyEq_sum_add_pow_mul (n+1)
  let g := fun t : ℝ => (n.factorial : ℝ)⁻¹ • w + t • F t
  have hfac : ∀ᶠ t in 𝓝 (0:ℝ), f t = t^n • g t := by
    filter_upwards [he] with t ht
    change f t = (∑ i ∈ Finset.range (n+1), (t ^ i / i.factorial) • iteratedDeriv i f 0) +
      t ^ (n+1) • F t at ht
    rw [ht, Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp only [g, w, zero_add, smul_add, ← mul_smul, div_eq_mul_inv, pow_succ]
    intro i hi
    rw [show iteratedDeriv i f 0 = 0 from hl i (Finset.mem_range.mp hi), smul_zero]
  have hg : ContinuousAt g 0 := continuousAt_const.add (continuousAt_id.smul hF.continuousAt)
  let p := fun t : ℝ => inner ℝ (z + t • v) (g t) * inner ℝ z w
  have hp : ContinuousAt p 0 :=
    ((continuousAt_const.add (continuousAt_id.smul continuousAt_const)).inner hg).mul
      continuousAt_const
  have hp0 : 0 < p 0 := by
    simp only [p, g, zero_smul, add_zero, real_inner_smul_right, mul_assoc]
    exact mul_pos (by positivity) (mul_self_pos.mpr hn)
  filter_upwards [hfac.filter_mono nhdsWithin_le_nhds,
    (hp.eventually (lt_mem_nhds hp0)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht ht' hpos
  change 0 < inner ℝ (z + t • v) (f t) * inner ℝ z w
  rw [ht, real_inner_smul_right, mul_assoc]
  exact mul_pos (pow_pos (mem_Ioi.mp hpos) _) ht'

theorem leading_radial_sign
    (ha : AnalyticAt ℝ (fun t : ℝ => X (z + t • v)) 0)
    (hl : ∀ i < n, iteratedDeriv i (fun t : ℝ => X (z + t • v)) 0 = 0)
    (hn : inner ℝ z (iteratedDeriv n (fun t : ℝ => X (z + t • v)) 0) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Real.sign (inner ℝ (z + t • v) (X (z + t • v))) =
      Real.sign (inner ℝ z (iteratedDeriv n (fun t : ℝ => X (z + t • v)) 0)) := by
  filter_upwards [leading_radial_pos ha hl hn] with t ht
  rcases mul_pos_iff.mp ht with ⟨h,k⟩|⟨h,k⟩
  · rw [Real.sign_of_pos h, Real.sign_of_pos k]
  · rw [Real.sign_of_neg h, Real.sign_of_neg k]

theorem first_radial_sign
    (ha : AnalyticAt ℝ (fun t : ℝ => X (z + t • v)) 0)
    (hg : ¬ (fun t : ℝ => X (z + t • v)) =ᶠ[𝓝 0] 0) :
    ∃ n : ℕ, (∀ i < n, iteratedDeriv i (fun t : ℝ => X (z + t • v)) 0 = 0) ∧
      iteratedDeriv n (fun t : ℝ => X (z + t • v)) 0 ≠ 0 ∧
      (inner ℝ z (iteratedDeriv n (fun t : ℝ => X (z + t • v)) 0) ≠ 0 →
        ∀ᶠ t in 𝓝[>] (0:ℝ), Real.sign (inner ℝ (z + t • v) (X (z + t • v))) =
          Real.sign (inner ℝ z (iteratedDeriv n (fun t : ℝ => X (z + t • v)) 0))) := by
  obtain ⟨n,h⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hg
  obtain ⟨hl,hn⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp
    (ha.analyticOrderAt_eq_natCast.mpr h)
  exact ⟨n,hl,hn,leading_radial_sign ha hl⟩

end Plane.Sector
