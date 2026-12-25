import Plane.EulerDefs
import Plane.Upper

/-! Discrete data for finite Euler computations. Only the graphs of the
two input routines have to be enumerable. Neither routine has to terminate
on an invalid field index. -/
namespace Plane.Euler
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Grid (E : Type) [NormedAddCommGroup E] where
  pt : ℕ → E
  dense : DenseRange pt
  count : ℕ → ℕ → ℕ → ℕ
  net : ℕ → ℕ → ℕ → ℕ → ℕ
  count_pr : Primrec (fun z : ℕ × ℕ × ℕ => count z.1 z.2.1 z.2.2)
  net_pr : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => net z.1 z.2.1 z.2.2.1 z.2.2.2)
  inside : ∀ a b d : ℕ, 0 < b → 0 < d → ∀ j < count a b d,
    ‖pt (net a b d j)‖ ≤ (a:ℝ)/b
  cover : ∀ a b d : ℕ, 0 < b → 0 < d → ∀ x : E, ‖x‖ ≤ (a:ℝ)/b →
    ∃ j < count a b d, ‖x - pt (net a b d j)‖ ≤ (1:ℝ)/d
  near : REPred (fun z : ℕ × ℕ × ℕ × ℕ × ℕ =>
    ‖pt z.1‖ + (z.2.2.2.1:ℝ)/z.2.2.2.2 < (z.2.1:ℝ)/z.2.2.1)
  far : REPred (fun z : ℕ × ℕ × ℕ × ℕ × ℕ =>
    (z.2.1:ℝ)/z.2.2.1 + (z.2.2.2.1:ℝ)/z.2.2.2.2 < ‖pt z.1‖)

structure Routines where
  bound : ℕ → ℕ → ℕ → Prop
  step : ℕ → ℕ → ℕ → ℕ → Prop
  bound_re : REPred (fun z : ℕ × ℕ × ℕ => bound z.1 z.2.1 z.2.2)
  step_re : REPred (fun z : ℕ × ℕ × ℕ × ℕ => step z.1 z.2.1 z.2.2.1 z.2.2.2)

structure Valid (g : Grid E) (p : Routines) (e : ℕ) (F : E → E) : Prop where
  get : ∀ R, ∃ M, p.bound e R M
  bounds : ∀ R M, p.bound e R M → Bounds F R M
  next : ∀ d, 0 < d → ∀ i, ∃ j, p.step e d i j
  approx : ∀ d, 0 < d → ∀ i j, p.step e d i j →
    ‖g.pt j - (g.pt i + ((1:ℝ)/d) • F (g.pt i))‖ ≤ ((1:ℝ)/d)^2

end Plane.Euler
