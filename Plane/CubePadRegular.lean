import Plane.CubePadData

/-! # Preservation of regularity and global orbit promises -/
noncomputable section
namespace Plane.Euler.Cube
open Pad (Extra OnCompact)
open Net (Pt)
open scoped ContDiff

variable {n : ℕ}

structure Regular (F : V n → V n) : Prop where
  smooth : ContDiff ℝ ∞ F
  gevrey : OnCompact F
  sole : ∀ z, F z = 0 ↔ z = 0
  complete : ∀ z, ∃ γ, γ 0 = z ∧ IsIntegralCurve γ (fun _ => F)

section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : E → E} {Y : G → G} {K : E ≃L[ℝ] G}

theorem conjugate_sole (h : ∀ z, K (X z) = Y (K z))
    (hu : ∀ z, Y z = 0 ↔ z = 0) (x : E) : X x = 0 ↔ x = 0 := by
  rw [← K.map_eq_zero_iff, h,hu,K.map_eq_zero_iff]

theorem conjugate_complete (h : ∀ z, K (X z) = Y (K z))
    (hc : ∀ z, ∃ γ, γ 0 = z ∧ IsIntegralCurve γ (fun _ => Y)) (x : E) :
    ∃ γ, γ 0 = x ∧ IsIntegralCurve γ (fun _ => X) := by
  obtain ⟨γ,h₀,hγ⟩ := hc (K x)
  refine ⟨K.symm ∘ γ,by simp [h₀],fun t => ?_⟩
  have he : X ((K.symm ∘ γ) t) = K.symm (Y (γ t)) := by
    apply K.injective
    rw [h,Function.comp_apply,K.apply_symm_apply,K.apply_symm_apply]
  simp only [he]
  exact K.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hγ t)

theorem conjugate_gevrey (h : ∀ z, K (X z) = Y (K z)) (hs : ContDiff ℝ ∞ Y)
    (hg : OnCompact Y) : OnCompact X := by
  intro σ hσ C hC
  let L := K.toContinuousLinearMap
  let H := K.symm.toContinuousLinearMap
  have he : X = H ∘ Y ∘ L := by
    funext z
    change X z = K.symm (Y (K z))
    rw [← h,K.symm_apply_apply]
  obtain ⟨a,ha,hb⟩ := hg σ hσ _ (hC.image L.continuous)
  let b := max 1 ‖H‖
  let c := max 1 ‖L‖
  have hb₁ : 1 ≤ b := le_max_left _ _
  have hc₁ : 1 ≤ c := le_max_left _ _
  have hb₀ := zero_lt_one.trans_le hb₁
  have hc₀ := zero_lt_one.trans_le hc₁
  refine ⟨b*a*c,by positivity,fun k x hx => ?_⟩
  have hn : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hh : ‖H‖ ≤ b^(k+1) :=
    (le_max_right _ _).trans (le_self_pow₀ hb₁ (Nat.succ_ne_zero _))
  have hl : ‖L‖^k ≤ c^(k+1) :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) k).trans
      (pow_le_pow_right₀ hc₁ (Nat.le_succ _))
  rw [he,H.iteratedFDeriv_comp_left (hs.comp L.contDiff).contDiffAt hn,
    L.iteratedFDeriv_comp_right hs x hn]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _)).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine (mul_le_mul hh (mul_le_mul (hb k (L x) ⟨x,hx,rfl⟩) hl (by positivity)
    (by positivity)) (by positivity) (by positivity)).trans ?_
  simp only [mul_pow]
  exact le_of_eq (by ring)

end

theorem regular_transport {F : ℕ → ℂ × Extra n → ℂ × Extra n}
    (h : Pad.Regular F) (e : ℕ) : Regular (transport (Pad.cartesian (F e))) := by
  have hs := cartesian_smooth (h.smooth e)
  have hg := conjugate_gevrey (cartesian_blocks _) (h.smooth e) (h.gevrey e)
  exact ⟨transport_smooth hs,conjugate_gevrey (transport_blocks _) hs hg,
    conjugate_sole (transport_blocks _) (conjugate_sole (cartesian_blocks _) (h.sole e)),
    conjugate_complete (transport_blocks _)
      (conjugate_complete (cartesian_blocks _) (h.complete e))⟩

end Plane.Euler.Cube
