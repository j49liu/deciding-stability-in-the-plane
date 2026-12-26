import Plane.ShearDivideDefs

/-! # Testing the transverse order of the adjugate pair on a graph -/
noncomputable section
namespace Plane.Foliate.Route
open Chain Euler Euler.Net Filter Topology Branch
open Resolve (GermMap Expansion Jet)

def low (e : ℕ) (Q : Poly) (a : ℕ) (p : Pair) (k : ℕ) :=
  Accept e Q ((dy e)^[k] p.1) a (tangent e Q) ∧
  Accept e Q ((dy e)^[k] p.2) a (tangent e Q)

def high (e : ℕ) (Q : Poly) (a : ℕ) (p : Pair) (k : ℕ) :=
  Reject e Q ((dy e)^[k] p.1) a ∨ Reject e Q ((dy e)^[k] p.2) a

def orderTest (e : ℕ) (Q : Poly) (a : ℕ) (p : Pair) (k : ℕ) :=
  0 < k ∧ (∀ j < k, low e Q a p j) ∧ high e Q a p k

section
variable {α : Type} [Primcodable α] {e a k : α → ℕ} {Q : α → Poly} {p : α → Pair}

theorem dy_pr' {q : α → Poly} (he : Primrec e) (hk : Primrec k) (hq : Primrec q) :
    Primrec (fun z => (dy (e z))^[k z] (q z)) :=
  Primrec.nat_iterate (h := fun z => dy (e z)) hk hq (dy_pr (he.comp .fst) .snd).to₂

theorem low_re (he : Primrec e) (hQ : Primrec Q) (ha : Primrec a) (hp : Primrec p)
    (hk : Primrec k) : REPred (fun z => low (e z) (Q z) (a z) (p z) (k z)) :=
  both (accept_re he hQ (dy_pr' he hk (Primrec.fst.comp hp)) ha (tangent_pr he hQ))
    (accept_re he hQ (dy_pr' he hk (Primrec.snd.comp hp)) ha (tangent_pr he hQ))

theorem high_re (he : Primrec e) (hQ : Primrec Q) (ha : Primrec a) (hp : Primrec p)
    (hk : Primrec k) : REPred (fun z => high (e z) (Q z) (a z) (p z) (k z)) :=
  either (reject_re he hQ (dy_pr' he hk (Primrec.fst.comp hp)) ha)
    (reject_re he hQ (dy_pr' he hk (Primrec.snd.comp hp)) ha)

theorem orderTest_re (he : Primrec e) (hQ : Primrec Q) (ha : Primrec a)
    (hp : Primrec p) (hk : Primrec k) :
    REPred (fun z => orderTest (e z) (Q z) (a z) (p z) (k z)) := by
  apply both (Primrec.nat_lt.comp (.const 0) hk).computablePred.to_re
  apply both _ (high_re he hQ ha hp hk)
  apply enum_all hk
  exact low_re (he.comp .fst) (hQ.comp .fst) (ha.comp .fst) (hp.comp .fst) .snd
end

variable {F : GermMap} {A : Jet} {e a k : ℕ} {Q : Poly} {p : Pair}
  {v : ℕ → Pt → ℝ} {P : Pt → ℝ} {ψ : ℝ → ℝ}

theorem dy_test (h : Chart e Q a v P ψ) (q : Poly) (j : ℕ) :
    Accept e Q ((dy e)^[j] q) a (tangent e Q) ↔
    ∀ᶠ x in 𝓝 (0:ℝ), iteratedDeriv j (fun y => Chain.eval v q ![x,y]) (ψ x) = 0 := by
  rw [h.accept,jet_zero (restrict_analytic h.system h.curve h.origin _)]
  apply eventually_congr
  filter_upwards [(graph_tends h).eventually (h.system.dy q j)] with x hx
  exact iff_of_eq (congrArg (· = 0) hx)

theorem orderTest_iff (h : Chart e Q a v P ψ)
    (hx : Resolve.Exceptional (some false) (pair p v) F) (hf : Expansion A F) :
    orderTest e Q a p k ↔ Exact F ψ k := by
  have hl (n : ℕ) : (∀ j < n, low e Q a p j) ↔ Vanishing F ψ n := by
    rw [Vanishing,← hx.vanish_iff hf h.curve h.origin]
    simp only [low,dy_test h]
    constructor
    · intro ht i j hj
      fin_cases i
      · exact (ht j hj).1
      exact (ht j hj).2
    exact fun ht j hj => ⟨ht 0 j hj,ht 1 j hj⟩
  have hh : high e Q a p k ↔ ¬ low e Q a p k := by
    rw [high,low,h.reject,h.reject,h.accept,h.accept]
    tauto
  rw [orderTest,Exact,hh,← hl,← hl,Nat.forall_lt_succ_right]
  tauto

end Plane.Foliate.Route
