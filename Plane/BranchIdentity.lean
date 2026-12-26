import Plane.BranchData
import Plane.BranchTestRE

/-!
# Deciding an analytic identity on a singularly presented graph

The input includes the numerator A and the integer a. The quotient P
and the implicit solution ψ occur only in the specification. The
algorithm does not need either as a Noetherian expression.
-/
noncomputable section
namespace Plane.Branch
open Chain Euler.Net Filter Topology Search
open Isolates.Level (read)

variable {e a : ℕ} {A : Poly} {v : ℕ → Pt → ℝ} {P : Pt → ℝ} {ψ : ℝ → ℝ}

theorem Chart.accept (h : Chart e A a v P ψ) (B : Poly) :
    Accept e A B a (tangent e A) ↔ jet (restrict v ψ B) = 0 := by
  constructor
  · rintro ⟨m,C,T,b,N,hm,ht,hb,hc,hz⟩
    have hr := relation h.system h.curve h.origin h.action hm
    apply bound_sound hr (h.lead hb) (h.table_iff.mp ht) hc
    intro j hj
    obtain ⟨x,hx,h₀⟩ := hz j hj
    exact ((h.hit B j x).mp hx).trans h₀
  intro hz
  obtain ⟨m,C,hm⟩ := monic e (tangent e A) B
  obtain ⟨T,ht⟩ := h.obtain_table C m
  obtain ⟨b,hb⟩ := h.obtain_lead
  have hn : read b ≠ 0 := (h.lead hb) ▸ h.unit
  obtain ⟨N,hN⟩ := bound_complete (fun i => jet (restrict v ψ (coeffPoly C m i)))
    (coeffPoly_top C m v ψ) hn (h.table_iff.mp ht)
  refine ⟨m,C,T,b,N,hm,ht,hb,hN,fun j _ => ?_⟩
  obtain ⟨x,hx⟩ := h.obtain_hit B j
  exact ⟨x,hx,((h.hit B j x).mp hx).symm.trans (by rw [hz,map_zero])⟩

/-- Lemma 7.3 with polynomial lists, algebraic initial values, and
the exceptional exponent as input. -/
theorem implicit_identity {D : ℕ → Prop} {index order : ℕ → ℕ} {p q : ℕ → Poly}
    {U : ℕ → ℕ → Pt → ℝ} {G : ℕ → Pt → ℝ} {φ : ℕ → ℝ → ℝ}
    (hi : Primrec index) (hp : Primrec p) (hq : Primrec q) (ha : Primrec order)
    (h : ∀ i, D i → Chart (index i) (p i) (order i) (U i) (G i) (φ i)) :
    DecidesOn D (fun i => ∀ᶠ t in 𝓝 (0:ℝ), Chain.eval (U i) (q i) ![t,φ i t] = 0) := by
  apply race (accept_re hi hp hq ha (tangent_pr hi hp)) (reject_re hi hp hq ha)
  intro i hd
  have H := h i hd
  have he := jet_zero (restrict_analytic H.system H.curve H.origin (q i))
  exact ⟨(H.accept (q i)).trans he,(H.reject (q i)).trans (not_congr he)⟩

end Plane.Branch
