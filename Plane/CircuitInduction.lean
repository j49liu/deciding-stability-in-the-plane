import Plane.CircuitTracks

/-! # Local passage laws suffice at every depth of real resolution -/
noncomputable section
namespace Plane.Foliate.Circuit
open Euler.Net AlgebraicSeries Resolve Filter Topology BlowupJet
variable {α : Type*} {C : Labels α}

/-- On a regular invariant edge all nearby section labels agree. -/
def RegularLaw (C : Labels α) :=
  ∀ {A : Jet} {F : Pt → Pt} {L : ℂ → ℝ} {i j : Bool}, Expansion A F →
    Inv A false → A (0,0) 1 ≠ 0 → Tracks (complexify F) (region false i j) L →
    Across C L false i j

/-- At a singular corner both axes are invariant. On the incident
half-axes one rate points inward and the other points outward. -/
def CornerLaw (C : Labels α) :=
  ∀ {A : Jet} {F : Pt → Pt} {L : ℂ → ℝ} {i j : Bool}, Expansion A F →
    Alone F → Inv A false → Inv A true → F 0 = 0 → Diagonal A →
    (AxisSign A true (sign i) (sign i) ↔ ¬AxisSign A false (sign j) (sign j)) →
    Tracks (complexify F) (region true i j) L → Across C L true i j

theorem compare (reg : RegularLaw C) (cor : CornerLaw C)
    {A : Jet} {F : Pt → Pt} {L : ℂ → ℝ} {b i j : Bool}
    (hf : Expansion A F) (ha : Alone F) (hq : Quiet F (region b i j))
    (ht : Tracks (complexify F) (region b i j) L)
    (hx : Inv A false) (hy : b = true → Inv A true) : Across C L b i j := by
  have hr := reduction hf ha b
  induction hr generalizing L i j with
  | @stop A F b he =>
    cases b
    · exact reg hf hx (free hf ha he hq).2 ht
    obtain ⟨hz,hd,hs⟩ := saddle hf ha he hx (hy rfl) hq
    exact cor hf ha hx (hy rfl) hz hd hs ht
  | @split A F b m G hs _ ih =>
    apply Children.across
    intro s c hc u hu
    apply ih s c hc (hs s c).expansion ((hs s c).alone ha)
      (hq.incident hf (hs s c) hc hu) (ht.incident (hs s c) hc hu)
      (hq.invariant hf ha hs s c)
    intro ho
    cases s
    · obtain ⟨hb,rfl⟩ : b = true ∧ c = 0 := by simpa [old] using ho
      exact (retained_inv_iff (hs _ _).leading).mpr (hy hb)
    · obtain rfl := hc rfl
      exact (retained_inv_iff (hs _ _).leading).mpr hx

end Plane.Foliate.Circuit
