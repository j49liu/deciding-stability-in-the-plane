import Plane.BlowupJetOrder

/-!
# Multiplicity and bad directions of an analytic pair
-/
noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries BlowupJet Finset

abbrev Jet := Index → Pt

structure Order (A : Jet) (m : ℕ) : Prop where
  low : AtLeast m A
  hit : ∃ p : Index, p.1 + p.2 = m ∧ A p ≠ 0

def child (A : Jet) (m : ℕ) (s : Bool) (c : ℝ) : Jet :=
  divide m (pull s c A)

variable {A : Jet} {m : ℕ}

theorem order_exists (ha : A ≠ 0) : ∃ m, Order A m := by
  classical
  have h : ∃ m, ∃ p : Index, p.1 + p.2 = m ∧ A p ≠ 0 := by
    by_contra! h
    exact ha (funext fun p => h _ p rfl)
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  intro p hp
  by_contra he
  exact Nat.find_min h hp ⟨p,rfl,he⟩

theorem Order.le (h : Order A m) {p : Index} (hp : A p ≠ 0) : m ≤ p.1 + p.2 :=
  le_of_not_gt fun hlt => hp (h.low p hlt)

theorem Order.pos (h : Order A m) (hz : A (0,0) = 0) : 0 < m := by
  obtain ⟨⟨i,j⟩,he,hp⟩ := h.hit
  change i+j = m at he
  by_contra hn
  exact hp (by rw [show i = 0 by omega, show j = 0 by omega,hz])

theorem Order.leading (h : Order A m) (s : Bool) (c : ℝ) : Leading m (pull s c A) := by
  obtain ⟨p,rfl,hp⟩ := h.hit
  exact ⟨h.low.pull_divisible,pull_row s c hp⟩

theorem Order.newAxis (h : Order A m) (s : Bool) (c : ℝ) :
    ∃ i ≤ m, child A m s c (0,i) ≠ 0 := by
  obtain ⟨i,hi⟩ := (h.leading s c).2
  exact ⟨i,le_of_not_gt fun h' => hi (pull_degree h'),by simpa [child,divide] using hi⟩

theorem oldAxis (A : Jet) (s : Bool) (m i : ℕ) :
    child A m s 0 (i,0) = A (if s then (0,i+m) else (i+m,0)) := by
  unfold child divide pull
  rw [sum_eq_single 0]
  · cases s <;> simp [source]
  · intro j _ hj
    simp [zero_pow hj]
  · simp

open Polynomial in
def slopePoly (A : Jet) (m : ℕ) (s : Bool) (k : Fin 2) : Polynomial ℝ :=
  ∑ i ∈ range (m+1), C (A (source s m i) k) * X ^ i

theorem slope_eval (A : Jet) (m : ℕ) (s : Bool) (k : Fin 2) (c : ℝ) :
    (slopePoly A m s k).eval c = child A m s c (0,0) k := by
  simp [slopePoly,Polynomial.eval_finsetSum,child,divide,pull,Finset.sum_apply]
  exact sum_congr rfl (fun i _ => mul_comm _ _)

theorem Order.polynomial (h : Order A m) (s : Bool) :
    ∃ k, slopePoly A m s k ≠ 0 := by
  obtain ⟨⟨a,b⟩,he,hp⟩ := h.hit
  change a+b = m at he
  obtain ⟨i,hi,hs⟩ : ∃ i ≤ m, source s m i = (a,b) := by
    cases s
    · exact ⟨b,by omega,Prod.ext (by simp [source];omega) rfl⟩
    · exact ⟨a,by omega,Prod.ext rfl (by simp [source];omega)⟩
  by_contra! h0
  apply hp
  funext k
  have h' := congrArg (fun p : Polynomial ℝ => p.coeff i) (h0 k)
  simpa [slopePoly,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    show i < m+1 by omega, hs] using h'

theorem Order.finite (h : Order A m) (s : Bool) :
    {c : ℝ | child A m s c (0,0) = 0}.Finite := by
  obtain ⟨k,hk⟩ := h.polynomial s
  apply (Polynomial.finite_setOfPred_isRoot hk).subset
  intro c hc
  rw [Set.mem_ofPred_eq,Polynomial.IsRoot,slope_eval]
  exact congrFun hc k

end Plane.Resolve
