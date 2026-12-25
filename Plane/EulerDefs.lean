import Plane.FlowDerivative

/-! Finite mesh estimates for semidecision on the domain of a maximal flow. -/
namespace Plane.Euler
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Traces (f : Evolution E) (F : E → E) : Prop :=
  ∀ x t, 0 ≤ t → f.live x t → HasDerivAt (f.run x) (F (f.run x t)) t

structure Bounds (F : E → E) (R M : ℕ) : Prop where
  speed : ∀ x, ‖x‖ ≤ (R:ℝ)+1 → ‖F x‖ ≤ M
  lip : ∀ x y, ‖x‖ ≤ (R:ℝ)+1 → ‖y‖ ≤ (R:ℝ)+1 → ‖F x - F y‖ ≤ M * ‖x-y‖

def Steps (F : E → E) (R : ℕ) (δ : ℝ) (z : ℕ → E) (L : ℕ) : Prop :=
  ∀ n < L, ‖z n‖ ≤ R → ‖z (n+1) - (z n + δ • F (z n))‖ ≤ δ^2

def B (M H : ℕ) : ℕ := 3^(M*H)*(1+H*(1+M^2))

structure Small (M H : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  speed : M*δ ≤ 1/4
  error : δ*B M H ≤ 1/4

end Plane.Euler
