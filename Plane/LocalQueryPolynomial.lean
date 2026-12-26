import Plane.LocalQueryGerm
import Plane.PoleRaysUniversal

/-! # Local stability queries on polynomial codes -/
noncomputable section
namespace Plane.Chain.Table
open AlgebraicSeries Search

theorem Compiled.queries {V : ℕ → ℂ → ℂ} (h : Compiled V) {index : ℕ → ℕ}
    (hi : Computable index) (he : ∀ e, V (index e) = -V e) :
    LocalQuery.Both (fun _ => True) V index := by
  have hm := h.decide (P := Monodromic) Chain.monodromy
  obtain ⟨hs,ht⟩ := h.off_monodromy Chain.incoming_decision
  obtain ⟨c,_,_,hc⟩ := h
  apply LocalQuery.Both.of_reverse hi (fun _ _ => trivial)
    (fun e _ => Filter.EventuallyEq.of_eq (he e))
    (fun e _ => (hc e).analytic) (fun e _ => (hc e).2)
  · exact ⟨_,((Rates.bit_computable _).mpr hm).partrec,fun _ _ => Part.mem_some _⟩
  exact ⟨restrict_decision hs (fun _ h => h.2),restrict_decision ht (fun _ h => h.2)⟩

end Plane.Chain.Table

namespace Plane.Evolution.PolynomialChart.Rational

/-- The degree and the rational table are both encoded in the input. -/
theorem local_queries : LocalQuery.Both (fun _ => True) polynomial negate :=
  Chain.Table.Compiled.queries polynomial_chain negate_pr.to_comp polynomial_negate

end Plane.Evolution.PolynomialChart.Rational
