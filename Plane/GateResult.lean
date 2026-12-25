import Plane.GateSmooth
import Plane.CutoffDynamics

/-! # The elementary two-sign construction on actual integral curves -/
noncomputable section
namespace Plane.Gate
open Pole Plane.Return.Cutoff Plane.Index Rates
open scoped ContDiff

def RegularRotation (f : ℂ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ OnCompact f ∧ ∀ n, iteratedFDeriv ℝ n f 0 =
    iteratedFDeriv ℝ n (fun z : ℂ => Complex.I*z) 0

theorem both {U : ℕ → ℕ → Prop} {H : Escape.Formula} (h : BandScore U H) (e : ℕ) :
    RegularRotation (Cutoff.field 1 (H e)) ∧ RegularRotation (Cutoff.field (-1) (H e)) := by
  let p := fun x : ℂ => (Cutoff.coeff (H e) x : ℂ)*x
  let J := fun z : ℂ => Complex.I*z
  obtain ⟨hs,hz,hc⟩ := perturbation h e
  have hj : ContDiff ℝ ∞ J := contDiff_const.mul contDiff_id
  have h₁ : Cutoff.field 1 (H e) = p + J := by
    funext z; simp [Cutoff.field,p,J,add_mul]
  have h₂ : Cutoff.field (-1) (H e) = -p + J := by
    funext z; simp [Cutoff.field,p,J,add_mul]
  rw [h₁,h₂]
  refine ⟨⟨hs.add hj,hc.add rotation_compact hs hj,?_⟩,
    ⟨hs.neg.add hj,hc.neg.add rotation_compact hs.neg hj,?_⟩⟩
  · intro n
    have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    rw [iteratedFDeriv_add (f := p) (hs.of_le hn) (hj.of_le hn)]
    simp only [Pi.add_apply,p,hz,zero_add,J]
  · intro n
    have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    rw [iteratedFDeriv_add (f := -p) (hs.neg.of_le hn) (hj.of_le hn),iteratedFDeriv_neg]
    simp only [Pi.add_apply,Pi.neg_apply,p,hz,neg_zero,zero_add,J]

theorem elementary :
    ∃ H, BandScore Shifted H ∧
    (∀ e, RegularRotation (Cutoff.field 1 (H e)) ∧ RegularRotation (Cutoff.field (-1) (H e))) ∧
    Complete PiThree (fun e => ODE.LS (Cutoff.field 1 (H e))) ∧
    Complete SigmaThree (fun e => ODE.LAS (Cutoff.field (-1) (H e))) ∧
    (∀ e, ¬ ODE.LAS (Cutoff.field 1 (H e)) ∧ ODE.LS (Cutoff.field (-1) (H e))) ∧
    (∀ e σ z, (Cutoff.field σ (H e) z = 0 ↔ z = 0) ∧
      ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => Cutoff.field σ (H e))) ∧
    (∀ e σ, σ ≠ 0 → ∀ z, z ≠ 0 →
      ((∃ X, ODE.Solves (Cutoff.field σ (H e)) z X ∧ ∃ t : ℝ, 0 < t ∧ X t = z) ↔
        ∃ n, ¬ Rates.Universal.U e n ∧ radius n = ‖z‖)) := by
  obtain ⟨H,h⟩ := shifted_score
  exact ⟨H,h,both h,Cutoff.dynamics h (fun e => (smooth h e).of_le (by simp))⟩

end Plane.Gate
