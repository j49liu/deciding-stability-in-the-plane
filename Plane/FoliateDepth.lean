import Plane.FoliateReduce

/-!
# Certifying reduction depth from the coefficients

A leading row fixes the exceptional exponent uniquely in every chart.
Consequently a depth certificate needs only the transformed jets. Under
isolation, analytic lifts exist at every stage and realize the same depth.
-/

noncomputable section
namespace Plane.Foliate
open Euler.Net BlowupJet
open Resolve (Jet Expansion)

def Depth : ℕ → Jet → Bool → Prop
  | 0 => Terminal
  | n+1 => fun A b => Terminal A b ∨ ∀ (s : Bool) (c : ℝ), (s = true → c = 0) →
      ∃ m, Leading m (numerator s c A) ∧ Depth n (child A s c m) (old b s c)

variable {A : Jet} {F : Pt → Pt} {b : Bool} {n : ℕ}

theorem Depth.terminal (ht : Terminal A b) (n : ℕ) : Depth n A b := by
  cases n
  · exact ht
  · exact Or.inl ht

theorem Level.depth (h : Level n A F b) : Depth n A b := by
  induction n generalizing A F b with
  | zero => exact h
  | succ n ih =>
    rw [Level] at h
    rcases h with ht|⟨m,G,step,hs⟩
    · exact Depth.terminal ht _
    exact Or.inr fun s c hc => ⟨m s c,(step s c).leading,ih (hs s c hc)⟩

theorem Depth.level (h : Depth n A b) (hf : Expansion A F) (ha : Alone F) :
    Level n A F b := by
  induction n generalizing A F b with
  | zero => exact h
  | succ n ih =>
    rw [Depth] at h
    rcases h with ht|hs
    · exact ht.level _
    choose m G step using steps hf ha
    refine Or.inr ⟨m,G,step,?_⟩
    intro s c hc
    obtain ⟨k,hk,hd⟩ := hs s c hc
    rw [hk.unique (step s c).leading] at hd
    exact ih hd (step s c).expansion ((step s c).alone ha)

theorem Depth.iff_level (hf : Expansion A F) (ha : Alone F) :
    Depth n A b ↔ Level n A F b :=
  ⟨fun h => h.level hf ha,Level.depth⟩

/-- At the first blow-up neither chart inherits an exceptional axis. -/
theorem root_iff (hf : Expansion A F) (ha : Alone F) :
    (∀ (s : Bool) (c : ℝ), (s = true → c = 0) →
      ∃ m, Leading m (numerator s c A) ∧ Depth n (child A s c m) false) ↔
    ∃ (m : Bool → ℝ → ℕ) (G : Bool → ℝ → Pt → Pt),
      (∀ s c, Step A F s c (m s c) (G s c)) ∧
      ∀ s c, (s = true → c = 0) → Level n (child A s c (m s c)) (G s c) false := by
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

theorem root_depth (hf : Expansion A F) (ha : Alone F) :
    ∃ n, ∀ (s : Bool) (c : ℝ), (s = true → c = 0) →
      ∃ m, Leading m (numerator s c A) ∧ Depth n (child A s c m) false := by
  obtain ⟨m,G,n,step,h⟩ := resolve hf ha
  exact ⟨n,(root_iff hf ha).mpr ⟨m,G,step,h⟩⟩

end Plane.Foliate
