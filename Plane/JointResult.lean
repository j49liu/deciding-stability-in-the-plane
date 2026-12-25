import Plane.JointOrbit
import Plane.JointVariation

/-! # The two-index family, with the periodic-orbit promise

At every return away from zero the normal variational equation has
a constant nonzero coefficient. Its positive multiplier differs from one.
-/
noncomputable section
namespace Plane.Joint
open Escape Evolution Rates Index
open scoped ContDiff

def NormalReturn (F : ℂ → ℂ) (w : ℂ) :=
  ∃ T μ : ℝ, 0 < T ∧ 0 < μ ∧ μ ≠ 1 ∧ orbit w 0 = w ∧ orbit w T = w ∧
    IsIntegralCurve (orbit w) (fun _ => F) ∧
    (∀ Z, Variational F (orbit w) Z → normal w (Z T) = μ * normal w (Z 0)) ∧
    (∃ Z, Variational F (orbit w) Z ∧ Z 0 = w ∧ normal w (Z T) ≠ normal w (Z 0)) ∧
    ∃ (d : ℝ) (v : ℝ → ℝ), d ≠ 0 ∧
      (∀ t, HasFDerivAt (squareRate F)
        (d • fderiv ℝ (fun z : ℂ => ‖z‖^2) (orbit w t)) (orbit w t)) ∧
      v 0 = 1 ∧ (∀ t, HasDerivAt v (d*v t) t) ∧ v T = μ

theorem joint_with_circles :
    ∃ F : ℕ → ℂ → ℂ, Complete Difference (fun i => ODE.LAS (F i)) ∧
      ∀ i, ContDiff ℝ ∞ (F i) ∧ (∀ n, iteratedFDeriv ℝ n (F i) 0 = 0) ∧
        (∃ L, LipschitzWith L (F i)) ∧ (∀ z, F i z = 0 ↔ z = 0) ∧
        ∃ g : Evolution ℂ, ODE.Realizes g (F i) ∧ g.ForwardComplete ∧
          ∀ w, w ≠ 0 → g.Returns w → NormalReturn (F i) w := by
  obtain ⟨H,K,hh,hk,hs,hl,hc⟩ := joint_theorem
  refine ⟨jointField H K,hc,fun i => ?_⟩
  obtain ⟨g,hg,ht,hr⟩ := orbit_model hh hk.toData i.unpair.1 i.unpair.2
  refine ⟨(hs i).1,(hs i).2,hl i,equilibrium hh hk.toData _ _,g,hg,ht,fun w hw hp => ?_⟩
  have hz := (hr w hw).mp hp
  obtain ⟨hT,hd,h0,he,ho,hv,v,hv0,hvd,_⟩ := variation (i := i) hh hk hw hz
  obtain ⟨hμ,hμ',hm⟩ := normal_multiplier (i := i) hh hk hw hz
  have hZ := joint_variational_solution (i := i) hh hk hw hz
  refine ⟨_,_,hT,hμ,hμ',h0,he,ho,hm,hZ,_,v,hd,hv,hv0,hvd,?_⟩
  rw [scalar_solution hvd,hv0,mul_one]

end Plane.Joint
