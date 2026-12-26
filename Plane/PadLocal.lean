import Plane.PadGevrey
import Plane.PadSmooth
import Plane.GateResult
import Plane.ApproxCutoff

/-! # The local complexity classes in dimension two plus n -/
noncomputable section
namespace Plane.Pad
open Euler.Net
open Escape (coords)
open Plane.Return.Cutoff (Shifted)
open scoped ContDiff

variable {n : ℕ}

/-- Cartesian presentation of the complex factor. -/
def cartesian (F : ℂ × Extra n → ℂ × Extra n) (x : Pt × Extra n) : Pt × Extra n :=
  (coords (F (coords.symm x.1,x.2)).1,(F (coords.symm x.1,x.2)).2)

structure Regular (F : ℕ → ℂ × Extra n → ℂ × Extra n) : Prop where
  smooth : ∀ e, ContDiff ℝ ∞ (F e)
  gevrey : ∀ e, OnCompact (F e)
  data : SmoothName (fun e => cartesian (F e))
  sole : ∀ e z, F e z = 0 ↔ z = 0
  complete : ∀ e z, ∃ γ, γ 0 = z ∧ IsIntegralCurve γ (fun _ => F e)

private theorem gate_regular (n : ℕ) {H : Escape.Formula} (h : BandScore Shifted H)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : ∀ e, Gate.RegularRotation (Cutoff.field σ (H e)))
    (hc : ∀ e z, (Cutoff.field σ (H e) z = 0 ↔ z = 0) ∧
      ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => Cutoff.field σ (H e))) :
    Regular (fun e => field n (Cutoff.field σ (H e))) := by
  refine ⟨fun e => smooth n (hs e).1,fun e => gevrey n (hs e).1 (hs e).2.1,?_,
    fun e => sole n (fun z => (hc e z).1),fun e => complete n (fun z => (hc e z).2)⟩
  exact smooth_name n (F := fun e p => coords (Cutoff.field σ (H e) (coords.symm p)))
    (fun e => coords.contDiff.comp ((hs e).1.comp coords.symm.contDiff))
    (Gate.field_uniform h hσ)

open Rates in
theorem local_dimensions (n : ℕ) :
    ∃ F G : ℕ → ℂ × Extra n → ℂ × Extra n, Regular F ∧ Regular G ∧
      Index.Complete PiThree (fun e => ODE.LS (F e)) ∧
      Index.Complete SigmaThree (fun e => ODE.LAS (G e)) ∧
      ∀ e, ¬ ODE.LAS (F e) ∧ ODE.LS (G e) := by
  obtain ⟨H,h,hs,hl,ha,ht,hc,_⟩ := Gate.elementary
  refine ⟨_,_,gate_regular n h (.inl rfl) (fun e => (hs e).1) (fun e => hc e 1),
    gate_regular n h (.inr rfl) (fun e => (hs e).2) (fun e => hc e (-1)),?_⟩
  simpa only [ls,las] using And.intro hl (And.intro ha ht)

end Plane.Pad
