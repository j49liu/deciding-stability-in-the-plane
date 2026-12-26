import Plane.FoliateFinite

/-! # Resolution with positive rational eigenvalue ratios excluded -/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet
open Resolve (Jet)

def Resonant (A : Jet) :=
  ∃ (p q : ℕ) (t : ℝ), 0 < p ∧ 0 < q ∧ t ≠ 0 ∧
    A (1,0) 0 = p*t ∧ A (0,1) 1 = q*t

def Adapted (A : Jet) (b : Bool) := Terminal A b ∧ (A (0,0) = 0 → ¬Resonant A)

inductive Refined : Jet → (Pt → Pt) → Bool → Prop where
  | stop {A F b} (ht : Adapted A b) : Refined A F b
  | split {A F b} (m : Bool → ℝ → ℕ) (G : Bool → ℝ → Pt → Pt)
      (step : ∀ s c, Step A F s c (m s c) (G s c))
      (next : ∀ s c, (s = true → c = 0) →
        Refined (child A s c (m s c)) (G s c) (old b s c)) : Refined A F b

def AdaptLevel : ℕ → Jet → (Pt → Pt) → Bool → Prop
  | 0 => fun A _ b => Adapted A b
  | n+1 => fun A F b => Adapted A b ∨
    ∃ (m : Bool → ℝ → ℕ) (G : Bool → ℝ → Pt → Pt),
      (∀ s c, Step A F s c (m s c) (G s c)) ∧
      ∀ s c, (s = true → c = 0) →
        AdaptLevel n (child A s c (m s c)) (G s c) (old b s c)

end Plane.Foliate
