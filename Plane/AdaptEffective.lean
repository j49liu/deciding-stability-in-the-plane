import Plane.AdaptResolve
import Plane.AdaptProgram
import Plane.Ratio

/-! # Computing the adapted height from the original Taylor programs -/
noncomputable section
namespace Plane.Foliate
open Euler Euler.Net AlgebraicSeries BlowupJet
open Eigen (Input)

set_option maxHeartbeats 600000 in
/-- A single uniform positive test checks a proposed bound on the
number of additional blow-ups after the first one. Every isolated
real singularity has some accepted bound. -/
theorem adapted_effective {g : Isolates.Graph} (hg : Isolates.Enumerable g) :
    ∃ R : ℕ → ℕ → Prop, Scalar.Enumerable R ∧
      ∀ {e A F}, Coefficients g e A → Resolve.Expansion A F → Alone F →
        (∀ n, R e n ↔ ∃ (m : Bool → ℝ → ℕ) (G : Bool → ℝ → Pt → Pt),
          (∀ s c, Step A F s c (m s c) (G s c)) ∧
          ∀ s c, (s = true → c = 0) → AdaptLevel n (child A s c (m s c)) (G s c) false) ∧
        ∃ n, R e n := by
  obtain ⟨Z,_,hz,_,ht⟩ := adapted_decision machine_re
  have hZ : Correct Z Adapted := fun he b x y hx hy => (ht he b x y hx hy).1
  let R := fun n e => atRoot ((extend Z)^[n] Z) e
  have hu : Scalar.Enumerable R := program hz
  refine ⟨fun e n => R n (BlowupJet.compile hg e),
    Resolve.use_re .snd ((compile_pr hg).comp .fst) hu,?_⟩
  intro e A F he hf ha
  have hh (n : ℕ) := adapt_root_correct (adapt_iterate_correct hZ n) ((recode hg).mpr he)
  obtain ⟨m,G,n,hs,hl⟩ := adapt_resolve hf ha
  have hn := (adapt_root_iff (n := n) hf ha).mpr ⟨m,G,hs,hl⟩
  exact ⟨fun k => (hh k).trans (adapt_root_iff hf ha),n,(hh n).mpr hn⟩

end Plane.Foliate
