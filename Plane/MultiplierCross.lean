import Plane.MultiplierBranch
import Plane.CrossComplete

/-! # Nonunit return derivatives for the two radial families -/
noncomputable section
namespace Plane.Cross
open Real Filter Topology Evolution Plane.Cycle Radial

variable {A : ℝ → ℝ} {f : Evolution ℂ} {x : ℂ}

private theorem square (A : ℝ → ℝ) (z : ℂ) :
    Joint.squareRate (field A) z = 2 * ‖z‖^2 * A (‖z‖^2) := by
  change 2 * (field A z * star z).re = _
  rw [field,mul_assoc,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re]
  ring

theorem radial_factor (hs : ContDiff ℝ 1 A) (hz : A (‖x‖^2) = 0) :
    Multiplier.Factor (field A) x (deriv (line A) ‖x‖) := by
  have hc : Continuous (dslope A (‖x‖^2)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    by_cases h : s = ‖x‖^2
    · subst s
      exact continuousAt_dslope_same.mpr (hs.differentiable one_ne_zero _)
    exact (continuousAt_dslope_of_ne h).mpr hs.continuous.continuousAt
  refine ⟨fun z => 2 * ‖z‖^2 * dslope A (‖x‖^2) (‖z‖^2),fun y hy => ⟨?_,?_⟩⟩
  · have hd := (hs.differentiable one_ne_zero (‖x‖^2)).hasDerivAt.comp
      (h := fun s : ℝ => s^2) ‖x‖ ((hasDerivAt_id' ‖x‖).pow 2)
    dsimp only
    rw [hy,dslope_same]
    unfold line
    erw [(hd.mul (hasDerivAt_id' ‖x‖)).deriv]
    simp [hz]
    ring
  apply Eventually.of_forall
  intro z
  refine ⟨by fun_prop,?_⟩
  have he := sub_smul_dslope A (‖x‖^2) (‖z‖^2)
  rw [hz,sub_zero,smul_eq_mul] at he
  rw [square,← he]
  ring

private theorem periodic (hs : ContDiff ℝ 1 A) (hb : Bounded A)
    (hd : f.Solves (field A)) (hx : x ≠ 0) (hp : f.Returns x) :
    Returns A x ∧ A (‖x‖^2) = 0 ∧
      ∀ t ≥ 0, f.live x t ∧ f.run x t = x * Complex.exp (t * Complex.I) := by
  obtain ⟨T,ht,hl,he⟩ := hp
  have hu := live_all ht hl he
  have ho : ODE.Solves (field A) x (f.run x) :=
    ⟨f.start _,fun s hs => (hd x s hs (hu s hs)).hasDerivWithinAt⟩
  have h : Returns A x := ⟨_,ho,_,ht,he⟩
  have hz := (returns_iff hs hb hx).mp h
  exact ⟨h,hz,fun t ht => ⟨hu t ht,ho.unique (rotates hz) (regular hs).locallyLipschitz ht⟩⟩

/-- At the first full turn the multiplier equals the exponential
of the derivative of the scalar radial equation times the period. -/
theorem return_derivative (hs : ContDiff ℝ 1 A) (hb : Bounded A) (ht : Transverse A)
    (hd : f.Solves (field A)) (hx : x ≠ 0) (hp : f.Returns x) :
    let d := deriv (line A) ‖x‖
    exp (d * (2*π)) ≠ 1 ∧ ∃ s : ReturnData f (field A) x,
      s.T = 2*π ∧ HasDerivAt s.branch.P (exp (d * (2*π))) 0 := by
  intro d
  obtain ⟨h,hz,ho⟩ := periodic hs hb hd hx hp
  have hw : field A x = (1:ℝ) • (Complex.I*x) := by simp [field,hz]
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖f.run x t‖ = ‖x‖ := by
    rw [(ho t ht).2,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  have he : f.run x (2*π) = x := by
    rw [(ho _ two_pi_pos.le).2]
    simp [Complex.exp_two_pi_mul_I]
  exact ⟨by rw [ne_eq,exp_eq_one_iff]; exact mul_ne_zero (ht x hx h).1 two_pi_pos.ne',
    (radial_factor hs hz).branch (regular hs).continuous hd hx hnorm hw one_ne_zero
      two_pi_pos (ho _ two_pi_pos.le).1 he⟩

theorem Transverse.hyperbolic (ht : Transverse A) (hs : ContDiff ℝ 1 A) (hb : Bounded A)
    (hd : f.Solves (field A)) (hx : x ≠ 0) (hp : f.Returns x) :
    Hyperbolic f (field A) x := by
  obtain ⟨hn,s,_,he⟩ := return_derivative hs hb ht hd hx hp
  exact ⟨s,_,hn,he⟩

variable {U : ℕ → ℕ → Prop} {H : Height} (h : Classified U H) (e : ℕ)

include h

theorem outside_hyperbolic (hd : f.Solves (field (outside H e)))
    (hx : x ≠ 0) (hp : f.Returns x) : Hyperbolic f (field (outside H e)) x :=
  (transverse_outside h e).hyperbolic (outside_smooth h e) (bounded_outside h e) hd hx hp

theorem inside_hyperbolic {σ : ℝ} (hσ : σ ≠ 0) (hd : f.Solves (field (inside H e σ)))
    (hx : x ≠ 0) (hp : f.Returns x) : Hyperbolic f (field (inside H e σ)) x :=
  (transverse_inside h e hσ).hyperbolic (inside_C1 h e σ) (bounded_inside h e σ) hd hx hp

end Plane.Cross
