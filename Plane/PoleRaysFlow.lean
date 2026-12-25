import Plane.FlowChart
import Plane.OscMaximal

/-!
# Complete flows in the two-pole chart

Each degree-j monomial is bounded by (1 + ‖z‖²)^d when j ≤ d.
Consequently the size of the rescaled field never exceeds the sum of
the coefficient norms. This gives a uniform speed bound for both signs.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart
open Plane.LocalFlow Set

def raw (d : ℕ) (C : ℕ → ℕ → ℂ) (z : ℂ) := ∑ j ∈ Finset.Icc 1 d, forms C j z
def field (d : ℕ) (C : ℕ → ℕ → ℂ) := plane d (forms C)
def bound (d : ℕ) (C : ℕ → ℕ → ℂ) :=
  ∑ j ∈ Finset.Icc 1 d, ∑ i ∈ Finset.range (j+1), ‖C j i‖

variable (d : ℕ) (C : ℕ → ℕ → ℂ)

theorem raw_regular : ContDiff ℝ 1 (raw d C) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (Finset.analyticAt_fun_sum (f := forms C) (Finset.Icc 1 d)
    (fun j _ => forms_analytic C j z)).contDiffAt

theorem raw_zero : raw d C 0 = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have h := forms_homogeneous C d j hj 0 0
  simpa [zero_pow (show j ≠ 0 by have := (Finset.mem_Icc.mp hj).1; omega)] using h

theorem regular : ContDiff ℝ 1 (field d C) :=
  contDiff_iff_contDiffAt.mpr fun z => (binary_charts C d z).1.contDiffAt

theorem zero : field d C 0 = 0 :=
  (plane_eq_zero_iff _ _ _).mpr (raw_zero d C)

theorem analytic_inversion : AnalyticAt ℝ (invField (-field d C)) 0 := by
  have he : invField (-field d C) = infinity d (forms C) := by
    funext w
    rw [transition (forms_homogeneous C d)]
    simp only [field,invField,Pi.neg_apply,inner_neg_right]
    module
  rw [he]
  exact (binary_charts C d 0).2.1

theorem estimate (z : ℂ) : ‖field d C z‖ ≤ bound d C := by
  let R := 1+‖z‖^2
  have hr : 1 ≤ R := le_add_of_nonneg_right (sq_nonneg _)
  have h : ‖z‖ ≤ R := by unfold R; nlinarith [sq_nonneg (‖z‖-1)]
  have hraw : ‖raw d C z‖ ≤ R^d * bound d C := by
    unfold raw bound
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    unfold forms
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    calc
      _ ≤ R^i * R^(j-i) := mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans h) _)
        (pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans h) _)
        (by positivity) (by have := zero_lt_one.trans_le hr; positivity)
      _ = R^j := by rw [← pow_add,Nat.add_sub_of_le hij]
      _ ≤ _ := pow_le_pow_right₀ hr (Finset.mem_Icc.mp hj).2
  change ‖speed d z • raw d C z‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (speed_pos _ _),speed,
    inv_mul_le_iff₀ (by positivity)]
  exact hraw

def forward := evolution (regular d C) (zero d C)
def backward := evolution (F := -field d C) (regular d C).neg (by simp [zero])

theorem solves_forward : (forward d C).Solves (field d C) :=
  evolution_solves (regular d C) (zero d C)

theorem solves_backward : (backward d C).Solves (-field d C) :=
  evolution_solves (regular d C).neg (by simp [zero])

theorem reverse : Reverses (forward d C) (backward d C) :=
  reverses (regular d C) (zero d C)

theorem complete_of_bounded {f : Evolution ℂ} {F : ℂ → ℂ} {M : ℝ}
    (hs : f.Solves F) (hm : ∀ z, ‖F z‖ ≤ M) : f.ForwardComplete := by
  intro x T hT
  refine live_of_finite_bound (R := M*T+‖x‖) hT ?_
  intro t ht hl
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := f.run x) (f' := fun t => F (f.run x t)) (a := 0) (b := t)
    (fun u hu => (hs x u hu.1 (live_mono hl hu)).hasDerivWithinAt)
    (fun _ _ => hm _) t (right_mem_Icc.mpr ht.1)
  rw [f.start,sub_zero] at h
  exact (norm_le_norm_sub_add _ x).trans (add_le_add_left
    (h.trans (mul_le_mul_of_nonneg_left ht.2 ((norm_nonneg _).trans (hm 0)))) _)

theorem complete_forward : (forward d C).ForwardComplete :=
  complete_of_bounded (solves_forward d C) (estimate d C)

theorem complete_backward : (backward d C).ForwardComplete :=
  complete_of_bounded (M := bound d C) (solves_backward d C) (fun z => by
    simpa using estimate d C z)

end Plane.Evolution.PolynomialChart
