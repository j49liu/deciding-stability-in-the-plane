import Plane.OscMaximal
import Plane.FlowLipschitz

/-!
# Existence of the inverted evolution

Gronwall's bound ensures completeness in either direction of time.
The construction uses only a Lipschitz estimate on the inverted field,
including at zero.
-/

open Set Filter Topology
open Plane.Evolution

namespace Plane.LocalFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : NNReal} {X : E → E} {f : Evolution E}

theorem exponential_bound (hX : LipschitzWith K X) (hz : X 0 = 0)
    (hf : f.Solves X) (x : E) {t : ℝ} (ht : 0 ≤ t) (hl : f.live x t) :
    ‖f.run x t‖ ≤ ‖x‖ * Real.exp (K*t) := by
  have hd (u : ℝ) (hu : u ∈ Ico (0:ℝ) t) :=
    hf x u hu.1 (live_mono hl (Ico_subset_Icc_self hu))
  have he := dist_le_of_trajectories_ODE (v := fun _ => X)
    (f := f.run x) (g := fun _ => (0:E)) (a := 0) (b := t)
    (δ := ‖x‖) (fun _ => hX) (continuous_run hl)
    (fun _ hu => (hd _ hu).hasDerivWithinAt)
    continuousOn_const (fun u _ => by rw [hz]; exact (hasDerivAt_const u 0).hasDerivWithinAt)
    (by simp [f.start]) t (right_mem_Icc.mpr ht)
  simpa using he

theorem complete_of_lipschitz [ProperSpace E] (hX : LipschitzWith K X)
    (hz : X 0 = 0) (hf : f.Solves X) : f.ForwardComplete := by
  intro x T hT
  refine live_of_finite_bound (R := ‖x‖ * Real.exp (K*T)) hT ?_
  intro t ht hl
  refine (exponential_bound hX hz hf x ht.1 hl).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) (norm_nonneg _)

theorem inverted_exists_lip [FiniteDimensional ℝ E] [CompleteSpace E]
    (hz : X 0 = 0) (hL : LipschitzWith K X) :
    ∃ f b g : Evolution E, f.Solves X ∧ b.Solves (fun z => -X z) ∧
      Inverted f b g ∧ ODE.Realizes g (invField X) ∧ g.Solves (invField X) := by
  have hneg : (-X) 0 = 0 := by simp [hz]
  have hg := invField_lipschitz hL hz
  have hf := evolution_solves_lip hL.locallyLipschitz hz
  have hb := evolution_solves_lip hL.locallyLipschitz.neg hneg
  have hy := evolution_solves_lip hg.locallyLipschitz (invField_zero X)
  refine ⟨_,_,_,hf,hb,?_,realizes_lip hg.locallyLipschitz (invField_zero X),hy⟩
  exact Inverted.of_field (reverses_lip hL.locallyLipschitz hz)
    (complete_of_lipschitz hL hz hf) (complete_of_lipschitz hL.neg hneg hb)
    (complete_of_lipschitz hg (invField_zero X) hy) hb hy hg

theorem inverted_exists {X : ℂ → ℂ} {K : NNReal}
    (_hX : ContDiff ℝ 1 X) (hz : X 0 = 0) (hL : LipschitzWith K X) :
    ∃ f b g : Evolution ℂ, f.Solves X ∧ b.Solves (fun z => -X z) ∧
      Inverted f b g ∧ ODE.Realizes g (invField X) ∧ g.Solves (invField X) :=
  inverted_exists_lip hz hL

end Plane.LocalFlow
