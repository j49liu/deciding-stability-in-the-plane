import Plane.ResolveCenterMark
import Plane.ResolveCompact

/-! # A simple implicit equation for a marked branch -/

noncomputable section
namespace Plane.Resolve
open Euler.Net Filter Topology

def HasTip (F : Pt → Pt) :=
  ∃ (a j : ℕ) (k : Fin 2) (P : Pt → ℝ) (ψ : ℝ → ℝ),
    AnalyticAt ℝ P 0 ∧
    (∀ᶠ z in 𝓝 (0:Pt), iteratedDeriv j (fun y => F ![z 0,y] k) (z 1) = z 0 ^ a * P z) ∧
    deriv (fun y => P ![0,y]) 0 ≠ 0 ∧ AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧
    (∀ᶠ x in 𝓝 (0:ℝ), P ![x,ψ x] = 0) ∧ (∀ᶠ x in 𝓝 (0:ℝ), F ![x,ψ x] = 0)

end Plane.Resolve
