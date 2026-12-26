import Plane.ApproxPole
import Plane.Gate

/-! # Uniform complex neighborhoods for the three cutoff arguments -/
noncomputable section
namespace Plane.Approx
open Euler.Net
open Escape (coords Formula)

def gateSet (H : Formula) (e : ℕ) := {p : Pt | coords.symm p ∈ Gate.active (H e)}

def gateScale (H : Formula) (e : ℕ) (p : Pt) :=
  t p + Gate.slope (coords.symm p)^2 + (Gate.gap (H e) (coords.symm p))⁻¹

theorem gate_weight (H : Formula) : Weight (gateSet H) (gateScale H) := by
  refine ⟨fun e p hp => ?_⟩
  have ha := inv_pos.mpr hp.2
  unfold gateScale t
  positivity

theorem gate_radius (p : Pt) : Gate.T (coords.symm p) = t p := by
  rw [Gate.T, one_div, Complex.sq_norm, Complex.normSq_apply, t, sq, sq]
  rfl

private theorem gate_size {H : Formula} (c : Center) (hc : c ∈ domain (gateSet H)) :
    Gate.size (H c.1) 2 (coords.symm c.2.2) ≤ scale (gateScale H) c ^ 2 := by
  have h₀ := (gate_weight H).nonneg _ _ hc.1
  have h₁ := (gate_weight H).large c hc
  have h₂ : 2 * (1 + gateScale H c.1 c.2.2) ≤ scale (gateScale H) c := by
    unfold scale
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) c.1, Nat.cast_nonneg (α := ℝ) c.2.1]
  rw [Gate.size, gate_radius]
  unfold gateScale at h₀ h₁ h₂ ⊢
  nlinarith

theorem gate_T (H : Formula) : Tube (gateSet H) (gateScale H) (fun _ => t) := by
  have hw := gate_weight H
  have hs := ((Tube.coord hw 0).pow hw 2).add hw ((Tube.coord hw 1).pow hw 2)
  apply hs.inv hw
  refine ⟨2, fun c hc => ?_⟩
  have hy : c.2.2 1 ≠ 0 := hc.1.1
  have hp : 0 < c.2.2 0^2 + c.2.2 1^2 := by positivity
  have h₁ := hw.large c hc
  rw [abs_of_pos hp, inv_le_comm₀ (by nlinarith) hp]
  have ht := (Gate.limits (r := 2) le_rfl hc.1).2.2.1
  rw [gate_radius] at ht
  exact ht.trans (gate_size c hc)

theorem gate_slope (H : Formula) : Tube (gateSet H) (gateScale H)
    (fun _ p => Gate.slope (coords.symm p)) := by
  have hw := gate_weight H
  have hi : Tube (gateSet H) (gateScale H) (fun _ p => (p 1)⁻¹) := by
    apply (Tube.coord hw 1).inv hw
    refine ⟨2, fun c hc => ?_⟩
    have hy : c.2.2 1 ≠ 0 := hc.1.1
    have h₁ := hw.large c hc
    rw [inv_le_comm₀ (by nlinarith) (abs_pos.mpr hy)]
    exact (Gate.limits (r := 2) le_rfl hc.1).2.2.2.2.trans (gate_size c hc)
  simp only [Gate.slope, div_eq_mul_inv]
  exact (Tube.coord hw 0).mul hw hi

theorem gate_q (H : Formula) : Tube (gateSet H) (gateScale H)
    (fun _ p => Gate.slope (coords.symm p)^2) :=
  (gate_slope H).pow (gate_weight H) 2

theorem gate_A {U : ℕ → ℕ → Prop} {H : Formula} (h : BandScore U H) :
    Tube (gateSet H) (gateScale H) (fun e p => (Gate.gap (H e) (coords.symm p))⁻¹) := by
  have hw := gate_weight H
  have hi : Tube (gateSet H) (gateScale H) (fun e p => Gate.gap (H e) (coords.symm p)) := by
    unfold Gate.gap
    simp_rw [gate_radius]
    apply (Tube.const hw 1).sub hw
    apply Tube.subst hw (g := fun _ p => ![Gate.slope (coords.symm p), t p]) h.syntax_
    intro i
    fin_cases i
    · exact gate_slope H
    · exact gate_T H
  apply hi.inv hw
  refine ⟨2, fun c hc => ?_⟩
  have h₁ := hw.large c hc
  rw [abs_of_pos hc.1.2, inv_le_comm₀ (by nlinarith) hc.1.2]
  exact (Gate.limits (r := 2) le_rfl hc.1).2.2.2.1.trans (gate_size c hc)

end Plane.Approx
