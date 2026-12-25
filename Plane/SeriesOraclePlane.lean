import Plane.SeriesOracleExact
import Plane.Radial

/-! # Cartesian coordinates for a rotating field and preservation of GAS -/
noncomputable section
namespace Plane.Euler.Net.Series
open Filter Topology

def cart (a : ℝ → ℝ) (x : Pt) : Pt :=
  ![a (x 0^2+x 1^2)*x 0 - x 1,a (x 0^2+x 1^2)*x 1 + x 0]

@[simp] theorem cart_origin (a : ℝ → ℝ) : cart a 0 = 0 := by
  funext i
  fin_cases i <;> simp [cart]

def plane : ℂ ≃L[ℝ] Pt := Complex.equivRealProdCLM.trans
  (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv

theorem cart_plane (a : ℝ → ℝ) (z : ℂ) : plane (Radial.field a z) = cart a (plane z) := by
  have h₀ (u : ℂ) : plane u 0 = u.re := rfl
  have h₁ (u : ℂ) : plane u 1 = u.im := rfl
  have hr : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  funext i
  fin_cases i <;> simp [cart,h₀,h₁,Radial.field,hr]

section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {X : E → E} {Y : G → G} {K : E ≃L[ℝ] G}

private theorem shift {x : E} {γ : ℝ → E} (h : ∀ z, K (X z) = Y (K z))
    (hc : ODE.Solves X x γ) : ODE.Solves Y (K x) (K ∘ γ) := by
  refine ⟨by simp [hc.1],fun t ht => ?_⟩
  simp only [Function.comp_apply,← h]
  exact K.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hc.2 t ht)

private theorem inverse (h : ∀ z, K (X z) = Y (K z)) :
    ∀ z, K.symm (Y z) = X (K.symm z) := by
  intro z
  apply K.injective
  rw [K.apply_symm_apply,h,K.apply_symm_apply]

private theorem small (L : E ≃L[ℝ] G) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : E, ‖x‖ < r → ‖L x‖ < ε := by
  obtain ⟨r,hr,ht⟩ := Metric.continuousAt_iff.mp (L.continuous.continuousAt (x := 0)) ε he
  exact ⟨r,hr,fun _ h => by simpa using ht (by simpa using h)⟩

private theorem move (h : ∀ z, K (X z) = Y (K z)) (hg : ODE.GAS X) : ODE.GAS Y := by
  constructor
  · intro ε he
    obtain ⟨r,hr,hb⟩ := small K he
    obtain ⟨δ,hδ,hs⟩ := hg.1 _ hr
    obtain ⟨d,hd,hc⟩ := small K.symm hδ
    refine ⟨d,hd,fun y hy => ?_⟩
    obtain ⟨⟨γ,hγ⟩,ht⟩ := hs _ (hc y hy)
    refine ⟨⟨_,by simpa only [K.apply_symm_apply] using shift h hγ⟩,?_⟩
    intro η hη t htime
    simpa only [Function.comp_apply,K.apply_symm_apply] using
      hb _ (ht _ (shift (inverse h) hη) t htime)
  · intro y
    obtain ⟨γ,hγ,ht⟩ := hg.2 (K.symm y)
    refine ⟨K ∘ γ,by simpa only [K.apply_symm_apply] using shift h hγ,?_⟩
    simpa using (K.continuous.tendsto 0).comp ht

end

theorem cart_gas (a : ℝ → ℝ) : ODE.GAS (cart a) ↔ ODE.GAS (Radial.field a) :=
  ⟨move (inverse (cart_plane a)),move (cart_plane a)⟩

end Plane.Euler.Net.Series
