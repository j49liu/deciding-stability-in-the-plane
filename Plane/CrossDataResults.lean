import Plane.CrossDataExact
import Plane.CrossDataOscillator
import Plane.CrossCount

/-! # The effective lower bounds with actual return maps and common jets -/
noncomputable section
namespace Plane.Cross
open Scalar Approx Radial Escape Rates Evolution
open scoped ContDiff

theorem outside_lipschitz {U : ℕ → ℕ → Prop} {H : Height} (h : Classified U H) (e : ℕ) :
    ∃ L, LipschitzWith L (field (outside H e)) := by
  let A (z : ℂ) := (-(H e 0 - 1)⁻¹ * (H e (‖z‖^2) - 1)) • z
  have hg : Function.HasTemperateGrowth A :=
    ((Function.HasTemperateGrowth.const (-(H e 0 - 1)⁻¹)).mul
      ((Joint.cross_growth h.toData e).sub (.const 1))).smul
        (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth
  have hi : Isometry (fun z : ℂ => Complex.I * z) := by
    rw [isometry_iff_dist_eq]
    intro x y
    simp [dist_eq_norm,← mul_sub]
  obtain ⟨L,hL⟩ := gauss_lip hg
  have he : field (outside H e) =
      (fun z => gauss z • A z) + (fun z : ℂ => Complex.I * z) := by
    funext z
    simp only [Radial.field,outside,gauss,A,Pi.add_apply,Complex.real_smul,
      Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_neg]
    ring
  rw [he]
  exact ⟨_,hL.add hi.lipschitzWith⟩

/-- The exterior reduction, including complete trajectories, bounded
forward orbits and a return derivative different from one. -/
theorem effective_outside :
    ∃ H, Classified Machine.First H ∧
      Index.Complete CoEnumerable (fun e => ODE.GAS (field (outside H e))) ∧
      (∀ j, Uniform (fun e p => coords (field (outside H e) (coords.symm p)) j)) ∧
      ∀ e, let F := field (outside H e)
        (∃ L, LipschitzWith L F) ∧ (∀ z, F z = 0 ↔ z = 0) ∧
        HasFDerivAt F ((-1+Complex.I:ℂ) • ContinuousLinearMap.id ℝ ℂ) 0 ∧
        (circles (outside H e) = ∅ ∨ ∃ a b, a < b ∧ circles (outside H e) = {a,b}) ∧
        (∀ z, ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => F)) ∧
        ∃ f : Evolution ℂ, ODE.Realizes f F ∧ f.Solves F ∧ f.ForwardComplete ∧
          (∀ x, ∃ R, ∀ t ≥ 0, ‖f.run x t‖ ≤ R) ∧
          (∀ x, x ≠ 0 → f.Returns x → Cycle.Hyperbolic f F x) := by
  obtain ⟨H,h⟩ := classified_exists Machine.first_enumerable
  refine ⟨H,h,gas_complete h,outside_uniform h,fun e => ⟨outside_lipschitz h e,sole _,
    linear_part h e,?_,outside_complete h e,outside_realization h e⟩⟩
  by_cases hp : Machine.Predicate e
  · obtain ⟨n,hn⟩ := (Machine.halts_iff_first e).mp hp
    obtain ⟨a,b,_,hab,he⟩ := zero_or_two e h n hn
    exact Or.inr ⟨a,b,hab,he⟩
  exact Or.inl (no_circles e h hp)

/-- The small-circle reductions use the same height for both signs. -/
theorem effective_single :
    ∃ H, Classified Universal.U H ∧
      Index.Complete PiTwo (fun e => ODE.LS (field (single H e 1))) ∧
      Index.Complete SigmaTwo (fun e => ODE.LAS (field (single H e (-1)))) ∧
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        (∀ j, Uniform (fun e p => coords (field (single H e σ) (coords.symm p)) j)) ∧
        ∀ e, let F := field (single H e σ)
          ContDiff ℝ ∞ F ∧ (∀ z, F z = 0 ↔ z = 0) ∧
          (∀ n, iteratedFDeriv ℝ n F 0 =
            iteratedFDeriv ℝ n (fun z : ℂ => Complex.I*z) 0) ∧
          (∀ z, ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => F)) ∧
          ∃ f : Evolution ℂ, ODE.Realizes f F ∧ f.Solves F ∧ f.ForwardComplete ∧
            Cycle.SmallHyperbolic f F ∧ ∀ x, x ≠ 0 → f.Returns x → Cycle.Hyperbolic f F x := by
  obtain ⟨H,h⟩ := classified_exists Universal.enumerable
  obtain ⟨hl,ha⟩ := single_classification h
  refine ⟨H,h,hl,ha,fun σ hs => ⟨single_uniform h hs,fun e => ?_⟩⟩
  have hn : σ ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  exact ⟨regular (single_smooth h e σ).1,sole _,single_jet h e σ,
    single_complete h e σ,single_realization h e hn⟩

end Plane.Cross

namespace Plane.Oscillator
open Approx Escape
open scoped ContDiff

theorem effective_oscillator (k : ℕ) :
    ∃ H N, Family k H N ∧
      Index.Complete Scalar.PiTwo (fun e => ODE.GAS (field (restoringForce H N e))) ∧
      (∀ j, Uniform (fun e p => coords (field (restoringForce H N e) (coords.symm p)) j)) ∧
      ∀ e, let F := field (restoringForce H N e)
        ContDiff ℝ ⊤ F ∧ (∀ z, divergence F z = -damping z.re) ∧
        (∀ j ≤ k, iteratedFDeriv ℝ j F 0 =
          iteratedFDeriv ℝ j (field (fun x => x*damping x)) 0) ∧
        ∃ f b : Evolution ℂ, f.Solves F ∧ b.Solves (fun z => -F z) ∧
          f.Reverses b ∧ f.ForwardComplete ∧ b.ForwardComplete ∧ f.LS ∧ f.Acyclic ∧
          (f.GAS ↔ ¬ Index.FiniteSection e) := by
  obtain ⟨H,N,A,s,rfl,_,_,_,_,hd,hf,hc,_⟩ := oscillator_unconditional k
  exact ⟨H,N,s,hc,s.field_uniform,fun e =>
    ⟨field_smooth (force_smooth (s.crossing.smooth e) N),hd e,fun _ => s.field_jet e,hf e⟩⟩

end Plane.Oscillator
