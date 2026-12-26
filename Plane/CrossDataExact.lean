import Plane.CrossDataUniform
import Plane.CrossDataSingle

/-! # Full derivative tables and the exact reductions with exponential damping -/
noncomputable section
namespace Plane.Cross
open Euler.Net Approx Rates Index
open Escape (coords)
open Return.Focus (Evaluable)
open scoped ContDiff

variable {U : ℕ → ℕ → Prop} {H : Height} (h : Classified U H)
include h

theorem single_bounds (σ : ℝ) : Bounds (fun e p => single H e σ (‖coords.symm p‖^2)) := by
  have hg := (Tube.const weight σ).mul weight
    ((reciprocal.regular weight h.formula).sub weight (Tube.const weight 1))
  have hs (e) : ContDiff ℝ ∞ (fun z : ℂ => single H e σ (‖z‖^2)) :=
    (single_smooth h e σ).1.comp (contDiff_norm_sq ℝ)
  apply damped_power one_ne_zero hg (fun e => (hs e).comp coords.symm.contDiff)
    (fun e => pull_flat (hs e) 0 (by
      rw [map_zero]; exact flat_radius (single_smooth h e σ).1 (single_smooth h e σ).2))
  intro e p hp
  have hn : coords.symm p ≠ 0 := by simpa
  rw [Function.comp_apply,single_pos H e σ (by positivity),sq_radius,t,pow_one]

theorem single_uniform {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (j : Fin 2) :
    Uniform (fun e p => coords (Radial.field (single H e σ) (coords.symm p)) j) := by
  have h₁ : Evaluable (fun _ _ => 1) := by simpa using Evaluable.nat 1
  have ha : Evaluable (fun _ _ => σ) := by
    rcases hσ with rfl | rfl
    · exact h₁
    · exact h₁.neg
  apply tabulate ((single_bounds h σ).rotate j)
  apply rotate_evaluable _ j
  have hi := inv_radius_evaluable
  have hu := ((ha.mul ((h.literal.evaluable hi).sub h₁)).mul hi.neg.exp).zero_at_origin
  convert hu using 1
  funext e p
  by_cases hp : p = 0
  · simp [hp,single]
  have hn : coords.symm p ≠ 0 := by simpa
  rw [single_pos H e σ (by positivity),ite_eq_right hp]

theorem single_jet (e : ℕ) (σ : ℝ) (n : ℕ) :
    iteratedFDeriv ℝ n (Radial.field (single H e σ)) 0 =
      iteratedFDeriv ℝ n (fun z : ℂ => Complex.I*z) 0 := by
  let g (z : ℂ) := single H e σ (‖z‖^2)
  let r (z : ℂ) := g z • z
  let J (z : ℂ) := Complex.I*z
  have hs := single_smooth h e σ
  have hg : ContDiff ℝ ∞ g := hs.1.comp (contDiff_norm_sq ℝ)
  have hi : ContDiff ℝ ∞ (id : ℂ → ℂ) := contDiff_id
  have hj : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hJ : ContDiff ℝ n J := contDiff_const.mul contDiff_id
  have hr : ContDiff ℝ n r := (hg.smul hi).of_le hj
  have hz : iteratedFDeriv ℝ n r 0 = 0 := by
    have hu := norm_iteratedFDeriv_smul_le hg hi 0 hj
    have h' (i : ℕ) : iteratedFDeriv ℝ i g 0 = 0 := flat_radius hs.1 hs.2 i
    simp only [h',norm_zero,mul_zero,zero_mul,Finset.sum_const_zero] at hu
    exact norm_eq_zero.mp (le_antisymm hu (norm_nonneg _))
  have he : Radial.field (single H e σ) = r + J := by
    funext z; simp [Radial.field,r,g,J,Complex.real_smul,add_mul]
  rw [he,iteratedFDeriv_add hr hJ,Pi.add_apply,hz,zero_add]

omit h in
theorem single_classification (hu : Classified Universal.U H) :
    Complete Scalar.PiTwo (fun e => ODE.LS (Radial.field (single H e 1))) ∧
    Complete Scalar.SigmaTwo (fun e => ODE.LAS (Radial.field (single H e (-1)))) := by
  have hl : (fun e => ODE.LS (Radial.field (single H e 1))) = fun e => ¬ FiniteSection e :=
    funext fun e => propext (single_ls hu e)
  have ha : (fun e => ODE.LAS (Radial.field (single H e (-1)))) = FiniteSection :=
    funext fun e => propext (single_las hu e)
  rw [hl,ha]
  exact ⟨infinite_complete,finite_complete⟩

end Plane.Cross
