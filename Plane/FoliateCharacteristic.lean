import Plane.FoliateDecisionArc
import Plane.FoliateNeg
import Plane.GermPredictor

/-!
# Characteristic decisions from Taylor data alone

The coefficient programs need only converge near the origin. The same
procedure applies to both time orientations without a supplied radius.
-/
noncomputable section
namespace Plane.AlgebraicSeries.Guess
open Euler.Net Foliate Search Filter Topology
open Resolve (Expansion)
open Escape (coords)

variable {g : Isolates.Graph} {D : ℕ → Prop} {V : ℕ → ℂ → ℂ}
    {e : ℕ} {A : Index → Pt} {F : ℂ → ℂ}

theorem Untailed.neg (h : Untailed g e A (pointField F)) :
    Untailed (reverseGraph g) e (-A) (pointField (-F)) := by
  obtain ⟨hc,hr⟩ := reverse_point h.toCoefficients h.represents
  exact ⟨hc,by rw [pointField_neg,Pi.neg_apply,h.zero,neg_zero],hr⟩

theorem Untailed.alone (h : Untailed g e A (pointField F)) (hi : Cycle.Isolated F) :
    Alone (pointField F) := by
  have hz : F 0 = 0 := by simpa [pointField] using h.zero
  obtain ⟨_,r,hr,hf⟩ := hi.point hz
  exact Metric.eventually_nhds_iff.mpr ⟨r,hr,fun {z} he => hf z (by simpa using he)⟩

theorem characteristic_search (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (hi : ∀ e, D e → Cycle.Isolated (V e)) (z : Bool) :
    Upper REPred D (fun e => answer z (Characteristic (V e))) := by
  obtain ⟨P,hp,hh⟩ := sign_search hg z
  refine ⟨P,hp,fun e he => ?_⟩
  obtain ⟨A,hA⟩ := h e he
  simpa only [complexify_point] using hh hA.toCoefficients hA.represents
    (hA.alone (hi e he)) hA.zero

theorem incoming_decision (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (hi : ∀ e, D e → Cycle.Isolated (V e)) :
    DecidesOn D (fun e => Characteristic (V e)) := by
  obtain ⟨Y,hy,ht⟩ := characteristic_search hg h hi true
  obtain ⟨N,hn,hf⟩ := characteristic_search hg h hi false
  exact race hy hn fun e he => ⟨ht e he,hf e he⟩

theorem time_reversal (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e))) :
    ∀ e, D e → ∃ A, Untailed (reverseGraph g) e A (pointField (-V e)) := by
  intro e he
  obtain ⟨A,hA⟩ := h e he
  exact ⟨_,hA.neg⟩

/-- The two decisions in Theorem 6.2. -/
theorem characteristic (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (hi : ∀ e, D e → Cycle.Isolated (V e)) :
    DecidesOn D (fun e => Characteristic (-V e)) ∧
      DecidesOn D (fun e => Characteristic (V e)) :=
  ⟨incoming_decision (V := fun e => -V e) (reverseGraph_re hg) (time_reversal h)
    (fun e he => (hi e he).neg),incoming_decision hg h hi⟩

theorem characteristic_tests (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (hi : ∀ e, D e → Cycle.Isolated (V e)) :
    Test D (fun e => Characteristic (-V e)) ∧ Test D (fun e => Characteristic (V e)) := by
  exact ⟨test_of_re (characteristic_search (V := fun e => -V e)
    (reverseGraph_re hg) (time_reversal h) (fun e he => (hi e he).neg) true),
    test_of_re (characteristic_search hg h hi true)⟩

theorem isolated_predictions (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (hi : ∀ e, D e → Cycle.Isolated (V e)) (hn : Nonaccumulation) :
    Predictions D V := by
  obtain ⟨ho,hc⟩ := characteristic_tests hg h hi
  exact isolated hg h hi ho hc hn

theorem predictions_of_arms (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (ha : Test (fun e => D e ∧ ¬ Cycle.Isolated (V e)) (fun e => ODE.LS (V e)))
    (hn : Nonaccumulation) : Predictions D V := by
  obtain ⟨ho,hc⟩ := characteristic_tests (D := fun e => D e ∧ Cycle.Isolated (V e))
    hg (fun e he => h e he.1) (fun _ he => he.2)
  exact full hg h ho hc ha hn

end Plane.AlgebraicSeries.Guess
