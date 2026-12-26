import Plane.BranchQuerySign

/-! # Finite formulas on the two halves of a marked graph -/

noncomputable section
namespace Plane.Branch
open Chain Euler.Net Filter Topology
open BlowupJet (sign)

def AtomTest (e : ℕ) (A : Poly) (a : ℕ) (p : Poly × Bool) (s : Bool) : Bool → Prop
  | true => (p.2 = true ∧ Signed e A p.1 a s false) ∨
      (p.2 = false ∧ Accept e A p.1 a (tangent e A))
  | false => (p.2 = true ∧ (Signed e A p.1 a s true ∨ Accept e A p.1 a (tangent e A))) ∨
      (p.2 = false ∧ Reject e A p.1 a)

def SideTest (e : ℕ) (A : Poly) (a : ℕ) (Q : Query) (s : Bool) : Bool → Prop
  | true => ∃ C ∈ Q, ∀ p ∈ C, AtomTest e A a p s true
  | false => ∀ C ∈ Q, ∃ p ∈ C, AtomTest e A a p s false

def QueryTest (e : ℕ) (A : Poly) (a : ℕ) (Q : Query) : Bool → Prop
  | true => SideTest e A a Q false true ∨ SideTest e A a Q true true
  | false => SideTest e A a Q false false ∧ SideTest e A a Q true false

variable {e a : ℕ} {A : Poly} {v : ℕ → Pt → ℝ} {P : Pt → ℝ} {ψ : ℝ → ℝ}

private def Assert (v : ℕ → ℝ) (p : Poly × Bool) : Prop :=
  if p.2 then 0 < value v p.1 else value v p.1 = 0

private theorem atom (h : Chart e A a v P ψ) (p : Poly × Bool) (s : Bool) :
    ∀ᶠ x in 𝓝[>] (0:ℝ),
      (AtomTest e A a p s true ↔ Assert (atPoint v (path ψ (sign s * x))) p) ∧
      (AtomTest e A a p s false ↔ ¬ Assert (atPoint v (path ψ (sign s * x))) p) := by
  obtain ⟨B,b⟩ := p
  filter_upwards [h.classify B s] with x hx
  have hr : Reject e A B a ↔ ¬ Accept e A B a (tangent e A) := by
    rw [h.reject,h.accept]
  cases b
  · simpa [AtomTest,Assert,hr] using! And.intro hx.1 (not_congr hx.1)
  have hn : (Signed e A B a s true ∨ Accept e A B a (tangent e A)) ↔
      ¬ 0 < restrict v ψ B (sign s * x) := by
    rw [hx.2.2,hx.1,not_lt,le_iff_lt_or_eq]
  simpa [AtomTest,Assert] using! And.intro hx.2.1 hn

theorem Chart.side (h : Chart e A a v P ψ) (Q : Query) (s : Bool) :
    ∀ᶠ x in 𝓝[>] (0:ℝ),
      (SideTest e A a Q s true ↔ Holds (atPoint v (path ψ (sign s * x))) Q) ∧
      (SideTest e A a Q s false ↔ ¬ Holds (atPoint v (path ψ (sign s * x))) Q) := by
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ C ∈ Q, ∀ p ∈ C,
      (AtomTest e A a p s true ↔ Assert (atPoint v (path ψ (sign s * x))) p) ∧
      (AtomTest e A a p s false ↔ ¬ Assert (atPoint v (path ψ (sign s * x))) p) := by
    apply (eventually_all_finite Q.finite_toSet).mpr
    intro C _
    exact (eventually_all_finite C.finite_toSet).mpr (fun p _ => atom h p s)
  filter_upwards [hh] with x hx
  constructor
  · constructor
    · rintro ⟨C,hC,hp⟩
      exact ⟨C,hC,fun p hmem => (hx C hC p hmem).1.mp (hp _ hmem)⟩
    rintro ⟨C,hC,hp⟩
    exact ⟨C,hC,fun p hmem => (hx C hC p hmem).1.mpr (hp _ hmem)⟩
  constructor
  · rintro hn ⟨C,hC,hp⟩
    obtain ⟨p,hm,hr⟩ := hn C hC
    exact (hx C hC p hm).2.mp hr (hp p hm)
  intro hn C hC
  by_contra! hp
  apply hn
  refine ⟨C,hC,fun p hm => ?_⟩
  exact by_contra fun hf => hp _ hm ((hx C hC p hm).2.mpr hf)

private theorem decide_half {p : ℝ → Prop} {yes no : Prop}
    (h : ∀ᶠ x in 𝓝[>] (0:ℝ), (yes ↔ p x) ∧ (no ↔ ¬ p x)) :
    (yes ↔ ∃ᶠ x in 𝓝[>] (0:ℝ), p x) ∧ (no ↔ ¬ yes) := by
  constructor
  · constructor
    · intro hy
      exact (h.mono fun _ hx => hx.1.mp hy).frequently
    intro hp
    obtain ⟨x,hp',hx⟩ := (hp.and_eventually h).exists
    exact hx.1.mpr hp'
  obtain ⟨x,hx⟩ := h.exists
  exact hx.2.trans (not_congr hx.1.symm)

private theorem either_half (p : ℝ → Prop) :
    (∃ᶠ t in 𝓝[≠] (0:ℝ), p t) ↔
      (∃ᶠ t in 𝓝[>] (0:ℝ), p (sign false * t)) ∨
      (∃ᶠ t in 𝓝[>] (0:ℝ), p (sign true * t)) := by
  simp only [← nhdsGT_sup_nhdsLT,frequently_sup,sign,Bool.false_eq_true,
    ↓reduceIte,one_mul,neg_one_mul]
  have hl : Tendsto Neg.neg (𝓝[<] (0:ℝ)) (𝓝[>] (0:ℝ)) := by simpa using
    (tendsto_neg_nhdsLT (a := (0:ℝ)))
  have hr : Tendsto Neg.neg (𝓝[>] (0:ℝ)) (𝓝[<] (0:ℝ)) := by simpa using
    (tendsto_neg_nhdsGT (a := (0:ℝ)))
  apply or_congr Iff.rfl
  refine ⟨fun hh => hl.frequently (p := fun x => p (-x)) ?_,fun hh => hr.frequently hh⟩
  simpa only [neg_neg] using hh

theorem Chart.query (h : Chart e A a v P ψ) (Q : Query) (b : Bool) :
    QueryTest e A a Q b ↔
      (b = true ↔ ∃ᶠ t in 𝓝[≠] (0:ℝ), Holds (fun i => v i ![t,ψ t]) Q) := by
  have hs (s : Bool) := decide_half (p := fun t =>
    Holds (fun i => v i ![sign s * t,ψ (sign s * t)]) Q) (h.side Q s)
  rw [either_half]
  cases b
  · rw [QueryTest,(hs false).2,(hs true).2,(hs false).1,(hs true).1]
    simp
  rw [QueryTest,(hs false).1,(hs true).1]
  simp

end Plane.Branch
