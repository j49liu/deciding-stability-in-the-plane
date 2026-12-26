import Plane.TaylorLevelRules
import Plane.TaylorJumpIterate

/-!
# Uniform halting-oracle searches for a bounded level and a forced split

Each successful test uses a finite tree of subqueries. The same oracle
suffices at every depth.
-/
namespace Plane.Foliate.TaylorLevel
open Jump (Semi)
open AlgebraicSeries BlowupJet
open Resolve (Expansion Jet GermMap)

theorem search_semi : Semi (fun p : ℕ × Node => search p.1 p.2) :=
  Jump.iterate (T := extendTree) leaf_semi extend_finite (fun {_} => extend_semi)

theorem split_semi : Semi (fun p : ℕ × ℕ × Option Bool => Split p.1 p.2) :=
  Jump.apply_rule (P := search) (T := branch) search_semi branch_finite
    (fun {_} h => Semi.of_re (branch_re h))

theorem level_iff {A : Jet} {F : GermMap} {e : ℕ}
    (he : Coefficients machine e A) (hf : Expansion A F) (n : ℕ) (b : Bool) :
    search n (e,some b) ↔ Resolve.Level n A F b :=
  (search_correct n he hf _).trans Resolve.Arm.enough_some

end Plane.Foliate.TaylorLevel
