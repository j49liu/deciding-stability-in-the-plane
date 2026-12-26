import Plane.CubePadRegular
import Plane.PadGlobal

/-! # Global promises in ordinary cube coordinates -/
noncomputable section
namespace Plane.Euler.Cube
open Pad (Extra)
open Net (Pt)
open scoped ContDiff

variable {n : ℕ}

structure EscapePromises (F : V n → V n) : Prop where
  smooth : ContDiff ℝ ∞ F
  sole : ∀ z, F z = 0 ↔ z = 0
  complete : ∀ z, ∃ γ, γ 0 = z ∧ IsIntegralCurve γ (fun _ => F)
  derivative : HasFDerivAt F ((-10 : ℝ) • ContinuousLinearMap.id ℝ (V n)) 0
  periodic : ∀ (γ : ℝ → V n) (T : ℝ), 0 < T → Function.Periodic γ T →
    IsIntegralCurve γ (fun _ => F) → ∀ t, γ t = 0
  stable : ODE.LS F

section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : E → E} {Y : G → G} {K : E ≃L[ℝ] G}

theorem conjugate_periodic (h : ∀ z, K (X z) = Y (K z))
    (hp : ∀ (γ : ℝ → G) (T : ℝ), 0 < T → Function.Periodic γ T →
      IsIntegralCurve γ (fun _ => Y) → ∀ t, γ t = 0)
    (γ : ℝ → E) (T : ℝ) (hT : 0 < T) (ht : Function.Periodic γ T)
    (hγ : IsIntegralCurve γ (fun _ => X)) (t : ℝ) : γ t = 0 := by
  apply K.injective
  rw [map_zero]
  refine hp (K ∘ γ) T hT (fun s => congrArg K (ht s)) ?_ t
  intro s
  simp only [Function.comp_apply,← h]
  exact K.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hγ s)

theorem conjugate_derivative (h : ∀ z, K (X z) = Y (K z)) {a : ℝ}
    (hh : HasFDerivAt Y (a • ContinuousLinearMap.id ℝ G) 0) :
    HasFDerivAt X (a • ContinuousLinearMap.id ℝ E) 0 := by
  have hs := K.symm.toContinuousLinearMap.hasFDerivAt.comp (0:E)
    ((show HasFDerivAt Y (a • ContinuousLinearMap.id ℝ G) (K.toContinuousLinearMap 0) by
      simpa only [map_zero] using hh).comp (0:E) K.toContinuousLinearMap.hasFDerivAt)
  have he : X = K.symm.toContinuousLinearMap ∘ Y ∘ K.toContinuousLinearMap := by
    funext z
    change X z = K.symm (Y (K z))
    rw [← h,K.symm_apply_apply]
  rw [he]
  convert hs using 1
  ext z
  simp

end

theorem escape_transport {F : ℕ → Pt × Extra n → Pt × Extra n}
    (h : Pad.EscapeData F) (e : ℕ) : EscapePromises (transport (F e)) :=
  ⟨transport_smooth (h.smooth e),conjugate_sole (transport_blocks _) (h.sole e),
    conjugate_complete (transport_blocks _) (h.complete e),
    conjugate_derivative (transport_blocks _) (h.derivative e),
    conjugate_periodic (transport_blocks _) (h.periodic e),
    (transport_ls _).mpr (h.stable e)⟩

end Plane.Euler.Cube
