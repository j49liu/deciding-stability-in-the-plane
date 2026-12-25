import Plane.OscEnergy

/-!
# Completeness in both time directions

Openness of the time domain supplies a uniform extension time on a compact
ball. For the oscillator the useful bound is on energy plus squared
position, since the potential need not be proper.
-/

open Filter Topology Set Metric

namespace Plane.Evolution

theorem live_of_finite_bound {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : Evolution E} {x : E} {T R : ℝ} (hT : 0 ≤ T)
    (h : ∀ t ∈ Icc (0:ℝ) T, f.live x t → ‖f.run x t‖ ≤ R) : f.live x T := by
  have hsub : closedBall (0:E) R ×ˢ ({0} : Set ℝ) ⊆
      {p : E × ℝ | f.live p.1 p.2} := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    exact f.initial _
  obtain ⟨u,v,_,hv,hu,hv',huv⟩ := generalized_tube_lemma
    (isCompact_closedBall _ _) isCompact_singleton f.domain hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hv' (mem_singleton 0)))
  have hhalf := half_pos hδ
  have hstep (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (hl : f.live x t) :
      f.live x (t + δ/2) := by
    apply (f.existence x _ _ ht.1 hhalf.le).mpr
    refine ⟨hl,huv (show (f.run x t,δ/2) ∈ u ×ˢ v from ⟨?_,?_⟩)⟩
    · exact hu (mem_closedBall_zero_iff.mpr (h _ ht hl))
    · exact hball (mem_ball_zero_iff.mpr
        (by rw [Real.norm_eq_abs,abs_of_pos hhalf]; exact half_lt_self hδ))
  have hmany (n : ℕ) : ∀ t ∈ Icc (0:ℝ) T, t ≤ n*(δ/2) → f.live x t := by
    induction n with
    | zero =>
      intro t ht hn
      have heq : t = 0 := le_antisymm (by simpa using hn) ht.1
      rw [heq]
      exact f.initial _
    | succ n ih =>
      intro t ht hn
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      rcases le_total t (n*(δ/2)) with he | he
      · exact ih t ht he
      · have hp : (n:ℝ)*(δ/2) ∈ Icc (0:ℝ) T := ⟨by positivity,he.trans ht.2⟩
        exact live_mono (hstep _ hp (ih _ hp le_rfl)) ⟨ht.1,hn⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (T/(δ/2))
  exact hmany n T (right_mem_Icc.mpr hT) ((div_lt_iff₀ hhalf).mp hn).le

end Plane.Evolution

namespace Plane.Oscillator
open Plane.Evolution

variable {a : ℝ → ℝ} {f : Evolution ℂ} {σ : ℝ}

structure PartialModel (f : Evolution ℂ) (a : ℝ → ℝ) (σ : ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  position : ∀ z t, 0 ≤ t → f.live z t →
    HasDerivAt (fun s => (f.run z s).re) (σ * (f.run z t).im) t
  velocity : ∀ z t, 0 ≤ t → f.live z t →
    HasDerivAt (fun s => (f.run z s).im) (σ * acceleration a (f.run z t)) t

noncomputable def control (a : ℝ → ℝ) (z : ℂ) := energy a z + z.re^2

theorem control_bound (ha : Restoring a) (z : ℂ) : ‖z‖^2 ≤ 2 * control a z := by
  rw [Complex.sq_norm,Complex.normSq_apply,control,energy]
  nlinarith [ha.potential_nonneg z.re,sq_nonneg z.re]

theorem control_rate (ha : Restoring a) (z : ℂ) (hs : σ = 1 ∨ σ = -1) :
    σ * (-damping z.re * z.im^2 + 2 * z.re * z.im) ≤ 4 * control a z := by
  have he := abs_le.mp (dissipation_bound ha z)
  unfold control
  unfold energy at *
  rcases hs with rfl | rfl
  · nlinarith [sq_nonneg (z.re-z.im),ha.potential_nonneg z.re,sq_nonneg z.re]
  · nlinarith [sq_nonneg (z.re+z.im),ha.potential_nonneg z.re,sq_nonneg z.re]

theorem PartialModel.control_deriv (h : PartialModel f a σ) (ha : Restoring a)
    {z : ℂ} {t : ℝ} (ht : 0 ≤ t) (hl : f.live z t) :
    HasDerivAt (fun s => control a (f.run z s))
      (σ * (-damping (f.run z t).re * (f.run z t).im^2 +
        2 * (f.run z t).re * (f.run z t).im)) t := by
  have dx := h.position z t ht hl
  have dy := h.velocity z t ht hl
  have hd := (((potential_deriv ha.continuous _).comp t dx).add
    ((dy.pow 2).div_const 2)).add (dx.pow 2)
  convert hd using 1
  · rfl
  · norm_num [acceleration]
    ring


theorem PartialModel.bound (h : PartialModel f a σ) (ha : Restoring a)
    {z : ℂ} {t : ℝ} (ht : 0 ≤ t) (hl : f.live z t) :
    control a (f.run z t) ≤ control a z * Real.exp (4*t) := by
  let g (u : ℝ) := control a (f.run z u) * Real.exp (-(4*u))
  have hd (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) :=
    (h.control_deriv ha hu.1 (live_mono hl hu)).mul
      (((hasDerivAt_id' u).const_mul 4).neg.exp)
  have ham : AntitoneOn g (Icc (0:ℝ) t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro u hu
    have hd' := (hd u (interior_subset hu)).deriv
    change deriv g u = _ at hd'
    change deriv g u ≤ 0
    rw [hd']
    simp only [Pi.neg_apply]
    nlinarith [mul_le_mul_of_nonneg_right (control_rate ha (f.run z u) h.sign)
      (Real.exp_pos (-(4*u))).le]
  have he := ham (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [g,Real.exp_neg,mul_zero,Real.exp_zero,inv_one,mul_one,f.start] at he
  exact (div_le_iff₀ (Real.exp_pos _)).mp (by rwa [div_eq_mul_inv])

theorem PartialModel.complete (h : PartialModel f a σ) (ha : Restoring a) :
    f.ForwardComplete := by
  intro z T hT
  refine live_of_finite_bound (R := Real.sqrt (2 * (control a z * Real.exp (4*T)))) hT ?_
  intro t ht hl
  have hz : 0 ≤ control a z := by nlinarith [control_bound ha z,sq_nonneg ‖z‖]
  apply Real.le_sqrt_of_sq_le
  refine (control_bound ha _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (h.bound ha ht.1 hl).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [ht.2])) hz)

theorem PartialModel.toModel (h : PartialModel f a 1) (ha : Restoring a) :
    Model f a where
  complete := h.complete ha
  position z t ht := by simpa using h.position z t ht (h.complete ha z t ht)
  velocity z t ht := by simpa using h.velocity z t ht (h.complete ha z t ht)

end Plane.Oscillator
