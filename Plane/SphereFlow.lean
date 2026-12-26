import Plane.PoleDecideOrbit
import Plane.GerkoOrbitCurve

/-! # Complete two-chart flows with no periodic orbits

The southern chart has field F. In the coordinate w = z/‖z‖² at the
opposite pole the same time orientation gives invField (-F).
-/
noncomputable section
namespace Plane.Sphere
open Evolution LocalFlow AlgebraicSeries Transverse

structure Charts (F : ℂ → ℂ) : Prop where
  south : ContDiff ℝ 1 F
  north : ContDiff ℝ 1 (invField (-F))
  sole : ∀ z, F z = 0 ↔ z = 0
  complete : ∀ z, ∃ γ, γ 0 = z ∧ IsIntegralCurve γ (fun _ => F)
  periodic : ∀ (γ : ℝ → ℂ) (T : ℝ), 0 < T → Function.Periodic γ T →
    IsIntegralCurve γ (fun _ => F) → ∀ t, γ t = 0

namespace Charts
variable {F : ℂ → ℂ} (h : Charts F)

include h

theorem zero : F 0 = 0 := (h.sole 0).mpr rfl

theorem isolated : Cycle.Isolated F :=
  ⟨1,one_pos,fun z hz _ => mt (h.sole z).mp hz⟩

theorem isolated_north : Cycle.Isolated (invField (-F)) := by
  refine ⟨1,one_pos,fun w hw _ => ?_⟩
  rw [Ne,PolynomialChart.invField_eq_zero_iff hw,Pi.neg_apply,neg_eq_zero,h.sole,invPoint_zero_iff]
  exact hw

def forward := evolution h.south h.zero
def backward := evolution (F := -F) h.south.neg (by simp [h.zero])

theorem forward_solves : h.forward.Solves F := evolution_solves h.south h.zero

theorem backward_solves : h.backward.Solves (-F) :=
  evolution_solves (A := -F) h.south.neg (by simp [h.zero])

theorem reverse : h.forward.Reverses h.backward := reverses h.south h.zero

theorem complete_forward : h.forward.ForwardComplete := by
  intro x t ht
  obtain ⟨γ,hγ,hd⟩ := h.complete x
  exact ((realizes h.south h.zero).maximal x γ
    ⟨hγ,fun t _ => (hd t).hasDerivWithinAt⟩ t ht).1

theorem complete_backward : h.backward.ForwardComplete := by
  intro x t ht
  obtain ⟨γ,hγ,hd⟩ := h.complete x
  have hh : ODE.Solves (-F) x (fun s => γ (-s)) := by
    refine ⟨by simpa using hγ,fun s _ => ?_⟩
    have hs := (hd (-s)).scomp s (hasDerivAt_id' s).neg
    simpa [Function.comp_def] using (hs.hasDerivWithinAt (s := Set.Ici (0:ℝ)))
  exact ((realizes (F := -F) h.south.neg (by simp [h.zero])).maximal _ _ hh t ht).1

theorem acyclic : h.forward.Acyclic := by
  intro x hx hr
  obtain ⟨γ,hγ,⟨T,hT,hp⟩,⟨a,b,hab⟩,_⟩ := hr.periodic_curve h.reverse h.forward_solves
    (mt (h.sole x).mp hx)
  have hz := h.periodic γ T hT hp hγ
  exact hab ((hz a).trans (hz b).symm)

theorem gas : h.forward.GAS ↔ ODE.GAS F := (realizes h.south h.zero).gas

theorem outgoing :
    Characteristic (-F) ↔ ∃ x, x ≠ 0 ∧ h.backward.Attracted x ∧ h.backward.HasDirection x :=
  characteristic_iff h.reverse.symm h.backward_solves
    (realizes (F := -F) h.south.neg (by simp [h.zero]))

theorem alternative (hs : AnalyticAt ℝ F 0) (hn : AnalyticAt ℝ (invField (-F)) 0)
    (ht : PoleTests h.forward h.backward) : h.forward.GAS ∨ h.backward.GAS := by
  have hz (z : ℂ) (hz : z ≠ 0) := mt (h.sole z).mp hz
  have hr := Pole.circuit_rays crossing_order hs.neg hn h.reverse h.complete_forward
    h.complete_backward h.forward_solves h.backward_solves
  have hc := ht.noCircuit h.reverse h.complete_forward h.complete_backward hr
  have hf := ordered_sections h.south.continuous hz h.complete_forward h.complete_backward
    h.reverse h.forward_solves
  have hb := ordered_sections (G := -F) h.south.continuous.neg
    (fun z h' => neg_ne_zero.mpr (hz z h')) h.complete_backward h.complete_forward
    h.reverse.symm h.backward_solves
  exact (h.reverse.acyclic_iff_gas h.complete_forward h.complete_backward hc hf hb).mp h.acyclic

end Charts
end Plane.Sphere
