import Plane.AdaptDefs
import Plane.FoliateDepth

/-! # Depth certificates for adapted reduction -/
noncomputable section
namespace Plane.Foliate
open Euler.Net BlowupJet
open Resolve (Jet Expansion)

def AdaptDepth : ℕ → Jet → Bool → Prop
  | 0 => Adapted
  | n+1 => fun A b => Adapted A b ∨ ∀ (s : Bool) (c : ℝ), (s = true → c = 0) →
      ∃ m, Leading m (numerator s c A) ∧ AdaptDepth n (child A s c m) (old b s c)

variable {A : Jet} {F : Pt → Pt} {b : Bool} {n : ℕ}

theorem Adapted.at_level (ht : Adapted A b) (n : ℕ) : AdaptLevel n A F b := by
  cases n
  · exact ht
  · exact Or.inl ht

theorem AdaptDepth.adapted (ht : Adapted A b) (n : ℕ) : AdaptDepth n A b := by
  cases n
  · exact ht
  · exact Or.inl ht

theorem AdaptLevel.depth (h : AdaptLevel n A F b) : AdaptDepth n A b := by
  induction n generalizing A F b with
  | zero => exact h
  | succ n ih =>
    rw [AdaptLevel] at h
    rcases h with ht|⟨m,G,step,hs⟩
    · exact AdaptDepth.adapted ht _
    exact Or.inr fun s c hc => ⟨m s c,(step s c).leading,ih (hs s c hc)⟩

theorem AdaptDepth.level (h : AdaptDepth n A b) (hf : Expansion A F) (ha : Alone F) :
    AdaptLevel n A F b := by
  induction n generalizing A F b with
  | zero => exact h
  | succ n ih =>
    rw [AdaptDepth] at h
    rcases h with ht|hs
    · exact Adapted.at_level ht _
    choose m G step using steps hf ha
    refine Or.inr ⟨m,G,step,?_⟩
    intro s c hc
    obtain ⟨k,hk,hd⟩ := hs s c hc
    rw [hk.unique (step s c).leading] at hd
    exact ih hd (step s c).expansion ((step s c).alone ha)

theorem AdaptDepth.iff_level (hf : Expansion A F) (ha : Alone F) :
    AdaptDepth n A b ↔ AdaptLevel n A F b :=
  ⟨fun h => h.level hf ha,AdaptLevel.depth⟩

/-- At the first blow-up neither chart inherits an exceptional axis. -/
theorem adapt_root_iff (hf : Expansion A F) (ha : Alone F) :
    (∀ (s : Bool) (c : ℝ), (s = true → c = 0) →
      ∃ m, Leading m (numerator s c A) ∧ AdaptDepth n (child A s c m) false) ↔
    ∃ (m : Bool → ℝ → ℕ) (G : Bool → ℝ → Pt → Pt),
      (∀ s c, Step A F s c (m s c) (G s c)) ∧
      ∀ s c, (s = true → c = 0) → AdaptLevel n (child A s c (m s c)) (G s c) false := by
  constructor
  · intro h
    choose m G step using steps hf ha
    refine ⟨m,G,step,?_⟩
    intro s c hc
    obtain ⟨k,hk,hd⟩ := h s c hc
    rw [hk.unique (step s c).leading] at hd
    exact hd.level (step s c).expansion ((step s c).alone ha)
  · rintro ⟨m,G,step,h⟩ s c hc
    exact ⟨m s c,(step s c).leading,(h s c hc).depth⟩

end Plane.Foliate
