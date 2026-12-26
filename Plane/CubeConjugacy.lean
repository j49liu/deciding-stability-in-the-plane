import Plane.CubePad
import Plane.PadLocal

/-! # Stability under a continuous linear change of coordinates -/
noncomputable section
namespace Plane.Euler.Cube
open Pad (Extra)
open Net (Pt)
open Filter Topology
open scoped ContDiff

section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : E → E} {Y : G → G} {K : E ≃L[ℝ] G}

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

private theorem move (h : ∀ z, K (X z) = Y (K z)) (hg : ODE.LS X) : ODE.LS Y := by
  intro ε he
  obtain ⟨r,hr,hb⟩ := small K he
  obtain ⟨δ,hδ,hs⟩ := hg _ hr
  obtain ⟨d,hd,hc⟩ := small K.symm hδ
  refine ⟨d,hd,fun y hy => ?_⟩
  obtain ⟨⟨γ,hγ⟩,ht⟩ := hs _ (hc y hy)
  refine ⟨⟨_,by simpa only [K.apply_symm_apply] using shift h hγ⟩,?_⟩
  intro η hη t htime
  simpa only [Function.comp_apply,K.apply_symm_apply] using
    hb _ (ht _ (shift (inverse h) hη) t htime)

private theorem basin (h : ∀ z, K (X z) = Y (K z)) (y : G)
    (hb : ODE.Basin X (K.symm y)) : ODE.Basin Y y := by
  obtain ⟨γ,hγ,ht⟩ := hb
  refine ⟨K ∘ γ,by simpa only [K.apply_symm_apply] using shift h hγ,?_⟩
  simpa using (K.continuous.tendsto 0).comp ht

private theorem attract (h : ∀ z, K (X z) = Y (K z)) (hg : ODE.LAS X) : ODE.LAS Y := by
  obtain ⟨hl,δ,hδ,hb⟩ := hg
  obtain ⟨d,hd,hc⟩ := small K.symm hδ
  exact ⟨move h hl,d,hd,fun y hy => basin h y (hb _ (hc y hy))⟩

private theorem global (h : ∀ z, K (X z) = Y (K z)) (hg : ODE.GAS X) : ODE.GAS Y :=
  ⟨move h hg.1,fun y => basin h y (hg.2 _)⟩

theorem conjugate_ls (h : ∀ z, K (X z) = Y (K z)) : ODE.LS X ↔ ODE.LS Y :=
  ⟨move h,move (inverse h)⟩

theorem conjugate_las (h : ∀ z, K (X z) = Y (K z)) : ODE.LAS X ↔ ODE.LAS Y :=
  ⟨attract h,attract (inverse h)⟩

theorem conjugate_gas (h : ∀ z, K (X z) = Y (K z)) : ODE.GAS X ↔ ODE.GAS Y :=
  ⟨global h,global (inverse h)⟩

end

variable {n : ℕ}

theorem transport_blocks (F : Pt × Extra n → Pt × Extra n) (z : V (2+n)) :
    (blocks n).toContinuousLinearEquiv (transport F z) =
      F ((blocks n).toContinuousLinearEquiv z) :=
  (blocks n).apply_symm_apply _

theorem transport_smooth {F : Pt × Extra n → Pt × Extra n} (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (transport F) :=
  (blocks n).symm.contDiff.comp (h.comp (blocks n).contDiff)

def complexBlocks (n : ℕ) : (Pt × Extra n) ≃L[ℝ] (ℂ × Extra n) :=
  Escape.coords.symm.prodCongr (ContinuousLinearEquiv.refl ℝ _)

theorem cartesian_blocks (F : ℂ × Extra n → ℂ × Extra n) (z : Pt × Extra n) :
    complexBlocks n (Pad.cartesian F z) = F (complexBlocks n z) := by
  change (Escape.coords.symm (Escape.coords (F (complexBlocks n z)).1),
    (F (complexBlocks n z)).2) = _
  rw [Escape.coords.symm_apply_apply]

theorem cartesian_smooth {F : ℂ × Extra n → ℂ × Extra n} (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (Pad.cartesian F) :=
  (complexBlocks n).symm.contDiff.comp (h.comp (complexBlocks n).contDiff)

theorem transport_ls (F : Pt × Extra n → Pt × Extra n) :
    ODE.LS (transport F) ↔ ODE.LS F := conjugate_ls (transport_blocks F)

theorem cartesian_ls (F : ℂ × Extra n → ℂ × Extra n) :
    ODE.LS (transport (Pad.cartesian F)) ↔ ODE.LS F :=
  (transport_ls _).trans (conjugate_ls (cartesian_blocks F))

theorem transport_las (F : Pt × Extra n → Pt × Extra n) :
    ODE.LAS (transport F) ↔ ODE.LAS F := conjugate_las (transport_blocks F)

theorem cartesian_las (F : ℂ × Extra n → ℂ × Extra n) :
    ODE.LAS (transport (Pad.cartesian F)) ↔ ODE.LAS F :=
  (transport_las _).trans (conjugate_las (cartesian_blocks F))

theorem transport_gas (F : Pt × Extra n → Pt × Extra n) :
    ODE.GAS (transport F) ↔ ODE.GAS F := conjugate_gas (transport_blocks F)

theorem cartesian_gas (F : ℂ × Extra n → ℂ × Extra n) :
    ODE.GAS (transport (Pad.cartesian F)) ↔ ODE.GAS F :=
  (transport_gas _).trans (conjugate_gas (cartesian_blocks F))

end Plane.Euler.Cube
