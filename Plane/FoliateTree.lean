import Plane.FoliateRank
import Plane.FoliateGrowth
import Plane.FoliateAxis
import Plane.FoliateRadial

/-! # Stopping at the points covered by the departure tests -/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet Resolve Filter Topology

def Diagonal (A : Jet) := A (1,0) 0 ≠ 0 ∨ A (0,1) 1 ≠ 0

/-- One invariant branch makes the linearization triangular. The
departure tests require only one nonzero diagonal entry. -/
def Terminal (A : Jet) (b : Bool) :=
  if b then (Inv A false ∨ Inv A true) ∧
      (A (0,0) ≠ 0 ∨ (Inv A false ∧ Inv A true ∧ Diagonal A))
  else A (0,0) 0 ≠ 0 ∨ Inv A false ∧ (A (0,0) ≠ 0 ∨ Diagonal A)

def old (b s : Bool) (c : ℝ) := s || (b && decide (c = 0))

inductive Reduced : Jet → (Pt → Pt) → Bool → Prop where
  | stop {A F b} (ht : Terminal A b) : Reduced A F b
  | split {A F b} (m : Bool → ℝ → ℕ) (G : Bool → ℝ → Pt → Pt)
      (step : ∀ s c, Step A F s c (m s c) (G s c))
      (next : ∀ s c, (s = true → c = 0) →
        Reduced (child A s c (m s c)) (G s c) (old b s c)) : Reduced A F b

variable {A : Jet} {F G : Pt → Pt} {b i j s : Bool} {a t d m : ℕ} {c : ℝ}

theorem Contact.order (hc : Contact A s i a) (ho : Order A d) : d ≤ a := by
  have hp : A (idx s a) ≠ 0 := fun he => hc.high (by rw [he];rfl)
  have he := ho.le hp
  cases s <;> simpa [idx] using he

theorem Order_zero (ho : Order A d) (hd : d = 0) : A (0,0) ≠ 0 := by
  obtain ⟨⟨i,j⟩,he,hh⟩ := ho.hit
  change i+j = d at he
  simpa [show i = 0 by omega,show j = 0 by omega] using hh

theorem free_hard (hc : Contact A false i a) (ht : ¬ Terminal A false) :
    Hard i a ∧ (i = true → A (1,0) 0 = 0) := by
  cases i
  · refine ⟨show 1 ≤ a from ?_,by simp⟩
    by_contra hn
    obtain rfl : a = 0 := by omega
    exact ht (Or.inl hc.high)
  · have hi := hc.flag.mp rfl
    constructor
    · change 2 ≤ a
      by_contra hn
      have h : a = 0 ∨ a = 1 := by omega
      rcases h with rfl|rfl
      · exact ht (Or.inr ⟨hi,.inl fun he => hc.high (congrFun he 1)⟩)
      · exact ht (Or.inr ⟨hi,.inr (.inr hc.high)⟩)
    · intro _
      by_contra h
      exact ht (Or.inr ⟨hi,.inr (.inl h)⟩)

theorem corner_hard (hc : Contact A false i a) (he : Contact A true j t)
    (ho : Order A d) (ht : ¬ Terminal A true) :
    Unresolved i j a t d := by
  constructor
  · intro hi
    by_contra hn
    exact ht ⟨hi.imp hc.flag.mp he.flag.mp,.inl (Order_zero ho (by omega))⟩
  rintro rfl rfl
  have hi := hc.flag.mp rfl
  have hj := he.flag.mp rfl
  have ha := hc.order ho
  have hb := he.order ho
  by_contra hn
  apply ht
  refine ⟨.inl hi,?_⟩
  by_cases hd : d = 0
  · exact .inl (Order_zero ho hd)
  refine .inr ⟨hi,hj,?_⟩
  rcases (show a = 1 ∨ t = 1 by omega) with rfl|rfl
  · exact .inr hc.high
  · exact .inl he.high

end Plane.Foliate
