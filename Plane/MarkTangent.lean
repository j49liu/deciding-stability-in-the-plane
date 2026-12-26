import Plane.BranchIdentity
import Plane.MarkJet

/-!
# The tangency identity on a marked graph

Both derivatives of the equation and the vertical derivatives of the
field components are chain expressions. Their scalar product can be
tested directly on the implicit graph, even at an exceptional point.
-/
noncomputable section
namespace Plane.Branch
open Chain Euler.Net Search Filter Topology

def tangencyNumerator (e : ℕ) (A M₁ M₂ : Poly) (k : ℕ) : Poly :=
  times (dx e A) ((dy e)^[k] M₁) ++ times (dy e A) ((dy e)^[k] M₂)

theorem tangencyNumerator_pr {α : Type} [Primcodable α]
    {e k : α → ℕ} {A M₁ M₂ : α → Poly}
    (he : Primrec e) (ha : Primrec A) (h₁ : Primrec M₁) (h₂ : Primrec M₂)
    (hk : Primrec k) :
    Primrec (fun i => tangencyNumerator (e i) (A i) (M₁ i) (M₂ i) (k i)) := by
  have hd {M : α → Poly} (hm : Primrec M) : Primrec (fun i => (dy (e i))^[k i] (M i)) :=
    Primrec.nat_iterate (h := fun i => dy (e i)) hk hm (dy_pr (he.comp .fst) .snd).to₂
  exact Primrec.list_append.comp (times_pr.comp (dx_pr he ha) (hd h₁))
    (times_pr.comp (dy_pr he ha) (hd h₂))

theorem Chart.tangency {e a : ℕ} {A : Poly} {v : ℕ → Pt → ℝ}
    {P : Pt → ℝ} {ψ : ℝ → ℝ} (h : Chart e A a v P ψ) (M₁ M₂ : Poly) (k : ℕ) :
    (∀ᶠ x in 𝓝 (0:ℝ), Chain.eval v (tangencyNumerator e A M₁ M₂ k) ![x,ψ x] = 0) ↔
    ∀ᶠ x in 𝓝 (0:ℝ),
      deriv (fun t => Chain.eval v A ![t,ψ x]) x *
        iteratedDeriv k (fun y => Chain.eval v M₁ ![x,y]) (ψ x) +
      deriv (fun y => Chain.eval v A ![x,y]) (ψ x) *
        iteratedDeriv k (fun y => Chain.eval v M₂ ![x,y]) (ψ x) = 0 := by
  have ht := graph_tends h
  apply eventually_congr
  filter_upwards [ht.eventually (h.system.dx A 1),ht.eventually (h.system.dy A 1),
    ht.eventually (h.system.dy M₁ k),ht.eventually (h.system.dy M₂ k)] with x hx hy h₁ h₂
  simp only [path,Matrix.cons_val_zero,Matrix.cons_val_one,Function.iterate_one,
    iteratedDeriv_one] at hx hy h₁ h₂
  rw [← hx,← hy,← h₁,← h₂]
  simp only [tangencyNumerator,Chain.eval,value_append,times_value]

/-- The order k and the exceptional exponent a are part of the input.
The algorithm requires no code for the implicit solution. -/
theorem tangency_identity {D : ℕ → Prop} {e a k : ℕ → ℕ} {A M₁ M₂ : ℕ → Poly}
    {v : ℕ → ℕ → Pt → ℝ} {P : ℕ → Pt → ℝ} {ψ : ℕ → ℝ → ℝ}
    (he : Primrec e) (hA : Primrec A) (h₁ : Primrec M₁) (h₂ : Primrec M₂)
    (ha : Primrec a) (hk : Primrec k)
    (h : ∀ i, D i → Chart (e i) (A i) (a i) (v i) (P i) (ψ i)) :
    DecidesOn D (fun i => ∀ᶠ x in 𝓝 (0:ℝ),
      deriv (fun t => Chain.eval (v i) (A i) ![t,ψ i x]) x *
        iteratedDeriv (k i) (fun y => Chain.eval (v i) (M₁ i) ![x,y]) (ψ i x) +
      deriv (fun y => Chain.eval (v i) (A i) ![x,y]) (ψ i x) *
        iteratedDeriv (k i) (fun y => Chain.eval (v i) (M₂ i) ![x,y]) (ψ i x) = 0) := by
  obtain ⟨f,hf,hs⟩ := implicit_identity he hA (tangencyNumerator_pr he hA h₁ h₂ hk) ha h
  refine ⟨f,hf,fun i hi => ?_⟩
  classical
  convert hs i hi using 1
  exact congrArg (fun p : Prop => if p then (1:ℕ) else 0)
    (propext ((h i hi).tangency (M₁ i) (M₂ i) (k i)).symm)

end Plane.Branch
