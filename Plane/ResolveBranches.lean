import Plane.ResolveShift

/-!
# Descent for a pair with non-isolated real zeros

After the first blow-up, x = 0 is always exceptional. The Boolean
records whether y = 0 is exceptional too. We use all finite slopes
and the single vertical direction in the second chart.
-/
noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries BlowupJet Filter Topology Finset

structure Mark (A : Jet) (F : GermMap) (m : ℕ) (ψ : ℝ → ℝ) : Prop where
  pos : 0 < m
  regular : A (0,m) ≠ 0
  analytic : AnalyticAt ℝ ψ 0
  zero : ψ 0 = 0
  vanish : ∀ k j, j < m → ∀ᶠ x in 𝓝 (0:ℝ), along F k j ψ x = 0

def corner (b s : Bool) (c : ℝ) : Bool := s || (b && decide (c = 0))

inductive Finished : Jet → GermMap → Bool → Prop where
  | unit {A : Jet} {F : GermMap} {b} (hn : F 0 ≠ 0) : Finished A F b
  | mark {A F m ψ} (h : Mark A F m ψ) : Finished A F false
  | split {A : Jet} {F : GermMap} {b m} (hz : F 0 = 0) (ho : Order A m)
      (G : Bool → ℝ → GermMap)
      (factor : ∀ s c, ∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G s c z)
      (expansion : ∀ s c, Expansion (child A m s c) (G s c))
      (branches : ∀ s c, (s = true → c = 0) →
        Finished (child A m s c) (G s c) (corner b s c)) : Finished A F b

structure Bad (A : Jet) (F : GermMap) (b : Bool) (a t : ℕ) : Prop where
  expansion : Expansion A F
  left : ∃ i ≤ a, A (0,i) ≠ 0
  right : b = true → ∃ i ≤ t, A (i,0) ≠ 0
  stuck : ¬ Finished A F b

def cost (b : Bool) (a t : ℕ) := if b then 2*(a+t) else 2*a+1

def Minimal (n : ℕ) := ∀ {A F b a t}, Bad A F b a t → n ≤ cost b a t

variable {A : Jet} {F : GermMap} {b : Bool} {a t n m : ℕ}

theorem Bad.zero (h : Bad A F b a t) : F 0 = 0 := by
  by_contra he
  exact h.stuck (.unit he)

theorem Bad.order (h : Bad A F b a t) : ∃ m, Order A m ∧ 0 < m ∧ m ≤ a := by
  obtain ⟨i,hi,hp⟩ := h.left
  obtain ⟨m,ho⟩ := order_exists (A := A) (fun he => hp (congrFun he _))
  exact ⟨m,ho,ho.pos (h.expansion.center.symm.trans h.zero),
    (ho.le hp).trans (by simpa using hi)⟩

theorem retain {s : Bool} (ho : Order A m) (hp : ∃ i ≤ t, A (axis s i) ≠ 0) :
    ∃ i ≤ t-m, child A m s 0 (i,0) ≠ 0 := by
  have hc : Contact A s 1 t := fun _ => hp
  exact hc.step ho 0 (by simp [keep])

theorem vertical (A : Jet) (m : ℕ) (c : ℝ) :
    child A m false c (0,m) = A (0,m) := by
  simp only [child,divide,zero_add,pull]
  rw [sum_eq_single m]
  · simp [source]
  · intro i hi hn
    have hl : i < m := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hn
    simp [Nat.choose_eq_zero_of_lt hl]
  · simp

/-- At minimum cost the only possible continuation is a free point
above a free point of unchanged multiplicity. -/
theorem Bad.next (h : Bad A F b a t) (hn : Minimal (cost b a t)) :
    b = false ∧ Order A a ∧ 0 < a ∧ ∃ (c : ℝ) (G : GermMap),
      (∀ᶠ z in 𝓝 (0:Pt), F (chart false c z) = z 0 ^ a • G z) ∧
      Bad (child A a false c) G false a 0 := by
  obtain ⟨m,ho,hm,hl⟩ := h.order
  choose G hg ht using h.expansion.step ho
  have hb : ¬ ∀ s c, (s = true → c = 0) →
      Finished (child A m s c) (G s c) (corner b s c) :=
    fun hh => h.stuck (.split h.zero ho G ht hg hh)
  push Not at hb
  obtain ⟨s,c,hc,hs⟩ := hb
  have hh := ho.newAxis s c
  have hright : b = true → m ≤ t := by
    intro he
    obtain ⟨i,hi,hp⟩ := h.right he
    exact (ho.le hp).trans (by simpa using hi)
  cases s with
  | true =>
    have he := hc rfl
    subst c
    have hv : Bad (child A m true 0) (G true 0) true m (a-m) :=
      ⟨hg _ _,hh,fun _ => retain (s := true) ho h.left,hs⟩
    have hw := hn hv
    cases b <;> simp [cost] at hw hright <;> omega
  | false =>
    cases b with
    | true =>
      have hrt := hright rfl
      by_cases hc : c = 0
      · subst c
        have hv : Bad (child A m false 0) (G false 0) true m (t-m) :=
          ⟨hg _ _,hh,fun _ => retain (s := false) ho (h.right rfl),by simpa [corner] using hs⟩
        have hw := hn hv
        simp [cost] at hw
        omega
      · have hv : Bad (child A m false c) (G false c) false m 0 :=
          ⟨hg _ _,hh,by simp,by simpa [corner,hc] using hs⟩
        have hw := hn hv
        simp [cost] at hw
        omega
    | false =>
      have hv : Bad (child A m false c) (G false c) false m 0 :=
        ⟨hg _ _,hh,by simp,by simpa [corner] using hs⟩
      have hw := hn hv
      simp [cost] at hw
      obtain rfl : m = a := by omega
      exact ⟨rfl,ho,hm,c,G false c,ht _ _,hv⟩

end Plane.Resolve
