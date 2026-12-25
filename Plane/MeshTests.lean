import Plane.Mesh

/-! Positive finite certificates for entry and exit. -/
namespace Plane.Euler
variable {E : Type} [NormedAddCommGroup E] (g : Grid E) (p : Routines)

def Trial (e R d L i k : ℕ) : Prop :=
  ∃ xs : List ℕ, xs[0]?.getD 0 = i ∧ xs[L]?.getD 0 = k ∧
    (∀ n < L, p.step e d (xs[n]?.getD 0) (xs[n+1]?.getD 0)) ∧
    (∀ n < L+1, ‖g.pt (xs[n]?.getD 0)‖ < R)

def Entry (e a b m t : ℕ) : Prop :=
  ∃ R M d : ℕ, p.bound e R M ∧ 0 < d ∧ 4*M ≤ d ∧ 4*B M t ≤ d ∧
    ∀ j < g.count a b d, ∃ k, Trial g p e R d (t*d) (g.net a b d j) k ∧
      ‖g.pt k‖ + (B M t:ℝ)/d < (1:ℝ)/(m+1)

def Exit (e m k : ℕ) : Prop :=
  ∃ R M d H L i j : ℕ, p.bound e R M ∧ 0 < d ∧ 4*M ≤ d ∧ 4*B M H ≤ d ∧
    L ≤ H*d ∧ ‖g.pt i‖ < (1:ℝ)/(k+1) ∧ Trial g p e R d L i j ∧
      (1:ℝ)/(m+1) + (B M H:ℝ)/d < ‖g.pt j‖

end Plane.Euler
