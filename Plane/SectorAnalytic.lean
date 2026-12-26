import Plane.SectorTest
import Plane.SectorAnalyticFan

/-! # The sector criterion for arbitrary nonzero analytic planar germs -/
namespace Plane.Sector
open Filter Topology

variable {X : ℂ → ℂ}

/-- Both the sector partition and the divided flows exist without
additional hypotheses on the germ. Accessibility is retained at an arm. -/
theorem analytic_test (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0)
    (hn : ¬ X =ᶠ[𝓝 0] 0) (hi : ¬ Cycle.Isolated X) :
    ∃ (R r : ℝ) (D : Reduction X R) (m : ℕ) (P : Fan (Fin (m+1)) r),
      0 < r ∧ r ≤ R ∧ P.Equilibria X ∧ (¬ ODE.LS X ↔ Departure D P) := by
  obtain ⟨R,hR,⟨D⟩⟩ := reduction ha hz hn
  obtain ⟨r,m,P,hr,hle,hm,he⟩ := analytic_fan ha hz hn hi R hR
  cases m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ m =>
    have hp : P.Equilibria X := fun z h => he z (norm_pos_iff.mp h.1) h.2
    exact ⟨R,r,D,m,P,hr,hle,hp,D.test P hr hle hp⟩

end Plane.Sector
