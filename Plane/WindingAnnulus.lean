import Plane.WindingSeparate
import Plane.PoleRays

/-! # The period annulus alternative in the complete polynomial chart -/

namespace Plane.Evolution.PolynomialChart

theorem annulus (d : ℕ) (C : ℕ → ℕ → ℂ) (h : Class d C)
    (ha : (forward d C).AnalyticReturns)
    (hfin : ((forward d C).Cycle '' {x | (forward d C).IsolatedCycle x}).Finite) :
    (∀ x, x ≠ 0 → (original d C).Returns x) ∨
    (((forward d C).Cycle '' (forward d C).Cycles).Finite ∧
      ∀ x ∈ (forward d C).Cycles, (forward d C).IsolatedCycle x) := by
  have hz : ∀ z, z ≠ 0 → field d C z ≠ 0 :=
    fun z h' => mt (plane_eq_zero_iff _ _ _).mp (h.1 z h')
  have hsep := Winding.separates (reverse d C) (complete_forward d C)
    (solves_forward d C) (regular d C).continuous hz
  have hr := (reverse d C).period_annulus_finite (by rw [Complex.rank_real_complex]; norm_num)
    (complete_forward d C) (complete_backward d C) (no_circuit d C h)
    (sections d C h.1).1 (sections d C h.1).2 ha hsep hfin
  exact hr.imp_left (fun H z hz' => ((retiming d C).2 z).mpr (H _ hz'))

end Plane.Evolution.PolynomialChart
