import Plane.FlowLocal

/-!
# A planar oscillator with Gaussian damping

Complex numbers are used as real coordinates (position, velocity).
The integral potential is defined for any continuous restoring force.
-/

open Filter Topology Set Metric
open Plane.Evolution

namespace Plane.Oscillator

noncomputable def damping (x : ℝ) := Real.exp (-(x^2))

noncomputable def potential (a : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, a t

noncomputable def energy (a : ℝ → ℝ) (z : ℂ) :=
  potential a z.re + z.im^2 / 2

noncomputable def acceleration (a : ℝ → ℝ) (z : ℂ) :=
  -damping z.re * z.im - a z.re

noncomputable def field (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ⟨z.im,acceleration a z⟩

structure Restoring (a : ℝ → ℝ) : Prop where
  continuous : Continuous a
  zero : a 0 = 0
  strict : ∀ x, x ≠ 0 → 0 < x * a x

/-- The two differential equations along the positive semiorbits. -/
structure Model (f : Evolution ℂ) (a : ℝ → ℝ) : Prop where
  complete : f.ForwardComplete
  position : ∀ z t, 0 ≤ t → HasDerivAt (fun s => (f.run z s).re) (f.run z t).im t
  velocity : ∀ z t, 0 ≤ t → HasDerivAt (fun s => (f.run z s).im)
    (acceleration a (f.run z t)) t

variable {f : Evolution ℂ} {a : ℝ → ℝ}

theorem damping_pos (x : ℝ) : 0 < damping x := Real.exp_pos _

theorem damping_le_one (x : ℝ) : damping x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

theorem damping_continuous : Continuous damping := by unfold damping; fun_prop

theorem potential_deriv (ha : Continuous a) (x : ℝ) :
    HasDerivAt (potential a) (a x) x :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
    (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt

theorem potential_continuous (ha : Continuous a) : Continuous (potential a) :=
  continuous_iff_continuousAt.mpr fun x => (potential_deriv ha x).continuousAt

@[simp] theorem potential_zero (a : ℝ → ℝ) : potential a 0 = 0 := by simp [potential]

@[simp] theorem energy_zero (a : ℝ → ℝ) : energy a 0 = 0 := by simp [energy]

theorem potential_even (ha : Function.Odd a) (x : ℝ) : potential a (-x) = potential a x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) a
  simp only [ha _,neg_zero,intervalIntegral.integral_neg] at h
  unfold potential
  rw [intervalIntegral.integral_symm,← h,neg_neg]

namespace Restoring
variable (ha : Restoring a)
include ha

theorem pos {x : ℝ} (hx : 0 < x) : 0 < a x :=
  pos_of_mul_pos_right (ha.strict x hx.ne') hx.le

theorem nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ a x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h,ha.zero]
  · exact (ha.pos h).le

theorem potential_increasing : StrictMonoOn (potential a) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (potential_continuous ha.continuous).continuousOn
  rw [interior_Ici]
  intro x hx
  rw [(potential_deriv ha.continuous x).deriv]
  exact ha.pos hx

theorem potential_decreasing : StrictAntiOn (potential a) (Iic 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic _)
    (potential_continuous ha.continuous).continuousOn
  rw [interior_Iic]
  intro x hx
  change x < 0 at hx
  rw [(potential_deriv ha.continuous x).deriv]
  exact neg_of_mul_pos_right (ha.strict _ hx.ne) hx.le

theorem potential_pos {x : ℝ} (hx : x ≠ 0) : 0 < potential a x := by
  rw [← potential_zero a]
  rcases lt_or_gt_of_ne hx with h | h
  · exact ha.potential_decreasing h.le (show 0 ∈ Iic (0:ℝ) by simp) h
  · exact ha.potential_increasing (show 0 ∈ Ici (0:ℝ) by simp) h.le h

theorem potential_nonneg (x : ℝ) : 0 ≤ potential a x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (ha.potential_pos hx).le

theorem energy_pos {z : ℂ} (hz : z ≠ 0) : 0 < energy a z := by
  unfold energy
  by_cases hx : z.re = 0
  · have hy : z.im ≠ 0 := fun hy => hz (Complex.ext hx hy)
    exact add_pos_of_nonneg_of_pos (ha.potential_nonneg _) (by positivity)
  · exact add_pos_of_pos_of_nonneg (ha.potential_pos hx) (by positivity)

theorem energy_continuous : Continuous (energy a) := by
  exact ((potential_continuous ha.continuous).comp Complex.continuous_re).add
    ((Complex.continuous_im.pow 2).div_const 2)

end Restoring

theorem energy_deriv {γ : ℝ → ℂ} {t : ℝ} (ha : Restoring a)
    (hp : HasDerivAt (fun s => (γ s).re) (γ t).im t)
    (hv : HasDerivAt (fun s => (γ s).im) (acceleration a (γ t)) t) :
    HasDerivAt (fun s => energy a (γ s)) (-damping (γ t).re * (γ t).im^2) t := by
  have hd := ((potential_deriv ha.continuous (γ t).re).comp t hp).add
    ((hv.pow 2).div_const 2)
  convert hd using 1
  · rfl
  norm_num [acceleration]
  ring

theorem dissipation_bound (ha : Restoring a) (z : ℂ) :
    |-damping z.re * z.im^2| ≤ 2 * energy a z := by
  rw [abs_mul,abs_neg,abs_of_pos (damping_pos _),abs_of_nonneg (sq_nonneg _),energy]
  nlinarith [ha.potential_nonneg z.re,mul_le_mul_of_nonneg_right
    (damping_le_one z.re) (sq_nonneg z.im)]

theorem Model.antitone (h : Model f a) (ha : Restoring a) (z : ℂ) :
    AntitoneOn (fun t => energy a (f.run z t)) (Ici 0) := by
  have hd (t : ℝ) (ht : 0 ≤ t) := energy_deriv ha (h.position z t ht) (h.velocity z t ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (f' := fun t => -damping (f.run z t).re * (f.run z t).im^2)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
  exact fun _ _ => mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (damping_pos _).le) (sq_nonneg _)

theorem Model.bound (h : Model f a) (ha : Restoring a) (z : ℂ)
    {t : ℝ} (ht : 0 ≤ t) : energy a (f.run z t) ≤ energy a z := by
  simpa [f.start] using h.antitone ha z (show 0 ∈ Ici (0:ℝ) by simp) ht ht

end Plane.Oscillator
