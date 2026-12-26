import Plane.BlowupAnalyticNumerator
import Plane.BlowupJetOrder
import Plane.BlowupJetDiff

/-!
# Convergent transforms and the change of speed

The coefficients computed by centered substitution and exceptional
division are the Taylor coefficients of the transformed germ. A single
absolute bound on a polydisk supplies all remainder estimates.
-/

noncomputable section
namespace Plane.BlowupJet
open Euler.Net AlgebraicSeries Filter Topology

variable {A B : Index → Pt} {F G : Pt → Pt} {m : ℕ}

theorem expansion (h : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term B z) (G z)) :
    HasFPowerSeriesAt G (series B) 0 ∧ ∃ r C : ℝ, 0 < r ∧ Majorant B r C ∧
      ∀ z, ‖z‖ ≤ r → HasSum (term B z) (G z) ∧
        ∀ k, ‖G z - (series B).partialSum k z‖ ≤ (‖z‖ / r)^k * C := by
  obtain ⟨r,C,hr,hb,hs⟩ := near_majorant h
  exact ⟨hb.expansion hr hs,r,C,hr,hb,fun z hz => ⟨hs z hz,hb.remainder hr hz (hs z hz)⟩⟩

variable (a s : Bool) (c : ℝ)

def transform (F : Pt → Pt) (z : Pt) :=
  if a then adj s c z (F (chart s c z)) else F (chart s c z)

theorem raw_near (h : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term A z) (F z)) :
    ∀ᶠ z in 𝓝 (0:Pt), HasSum (term (raw a s c A) z) (transform a s c F z) := by
  cases a
  · exact pull_near s c h
  · exact numerator_near s c h

theorem divided_transform (h : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term A z) (F z))
    (hd : Divisible m (raw a s c A)) :
    ∃ G : Pt → Pt, HasFPowerSeriesAt G (series (divide m (raw a s c A))) 0 ∧
      (∀ᶠ z in 𝓝 (0:Pt), HasSum (term (divide m (raw a s c A)) z) (G z)) ∧
      (∀ᶠ z in 𝓝 (0:Pt), transform a s c F z = (z 0^m) • G z) := by
  obtain ⟨G,hs,he⟩ := divide_near (raw_near a s c h) hd
  exact ⟨G,(expansion hs).1,hs,he⟩

theorem lift_deriv {z : Pt} (h : adj s c z (F (chart s c z)) = (z 0^m) • G z)
    (hz : z 0 ≠ 0) :
    fderiv ℝ (chart s c) z (G z) = ((jac s c z).det / z 0^m) • F (chart s c z) := by
  have he := fderiv_adj s c z (F (chart s c z))
  rw [h,map_smul] at he
  rw [jac_det,div_eq_inv_mul, mul_smul,← he,inv_smul_smul₀ (pow_ne_zero _ hz)]

theorem maximal_lift (h : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term A z) (F z)) (hne : A ≠ 0) :
    ∃ (m : ℕ) (G : Pt → Pt), Leading m (numerator s c A) ∧
      HasFPowerSeriesAt G (series (divide m (numerator s c A))) 0 ∧
      (∀ᶠ z in 𝓝 (0:Pt), HasSum (term (divide m (numerator s c A)) z) (G z)) ∧
      (∀ᶠ z in 𝓝 (0:Pt), adj s c z (F (chart s c z)) = (z 0^m) • G z ∧
        (z 0 ≠ 0 → fderiv ℝ (chart s c) z (G z) = ((jac s c z).det / z 0^m) • F (chart s c z))) := by
  obtain ⟨m,hm⟩ := leading_exists (raw_ne_zero (a := true) (s := s) (c := c) hne)
  obtain ⟨G,hG,he⟩ := lift_near s c h hm.1
  exact ⟨m,G,hm,(expansion hG).1,hG,he.mono fun _ hz => ⟨hz,lift_deriv s c hz⟩⟩

end Plane.BlowupJet
