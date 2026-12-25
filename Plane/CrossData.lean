import Mathlib

/-! # Analytic and tail estimates shared with the oscillator -/
namespace Plane.Cross

structure Data (U : ℕ → ℕ → Prop) (H : ℕ → ℝ → ℝ) : Prop where
  smooth : ∀ e, ContDiff ℝ ⊤ (H e)
  large : ∀ e n, U e n → ∃ t : ℝ, (n : ℝ) < t ∧ H e t = 1
  tail : ∀ e, Set.Finite {n | U e n} → ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → 2 < H e t
  growth : ∀ n : ℕ, ∃ d : ℕ, ∀ e, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ |t| →
    |iteratedDeriv n (H e) t| ≤ C * (1 + |t|)^d

end Plane.Cross
