import Plane.GermIsolation
import Plane.AlgebraicSeriesGuess
import Plane.PassageSystemPredict

/-! # Combining the local tests without a second limit

A prediction at a given stage uses the current answers of all the tests.
Neither the predictors nor the promise domains need a stopping modulus.
-/
namespace Plane.AlgebraicSeries.Guess
open Euler.Net Filter Return.Predictor Scalar Machine

def Test (D A : ℕ → Prop) :=
  ∃ T : ℕ → ℕ → Bool, Primrec₂ T ∧ ∀ e, D e → ∀ᶠ n in atTop, T e n = true ↔ A e

variable {D : ℕ → Prop} {V : ℕ → ℂ → ℂ} {g : Isolates.Graph}

theorem test_of_re {A : ℕ → Prop} (h : Upper REPred D A) : Test D A := by
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨b,hr,he⟩ := bounded_matrix hB
  refine ⟨fun i n => if BoundedTrace (b i) n then true else false,
    Primrec.ite (boundedTrace_primrecRel.comp (hr.comp .fst) .snd) (.const true) (.const false),
    fun i hi => ?_⟩
  rw [← hb i hi,he]
  by_cases hp : Predicate (b i)
  · obtain ⟨n,hn⟩ := (predicate_iff_exists_bound _).mp hp
    filter_upwards [eventually_ge_atTop n] with t ht
    simp [hp,boundedTrace_mono ht hn]
  filter_upwards with t
  simp [hp,show ¬ BoundedTrace (b i) t from fun h => hp (boundedTrace_sound h)]

def Predictions (D : ℕ → Prop) (V : ℕ → ℂ → ℂ) :=
  ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
    ∀ᶠ n in atTop, Correct (ODE.LS (V e)) (ODE.LAS (V e)) (G e n)

theorem split {A : ℕ → Prop} (h : Test D A)
    (hl : Predictions (fun i => D i ∧ A i) V)
    (hr : Predictions (fun i => D i ∧ ¬ A i) V) : Predictions D V := by
  obtain ⟨T,hT,ht⟩ := h
  obtain ⟨L,hL,hl⟩ := hl
  obtain ⟨R,hR,hr⟩ := hr
  refine ⟨fun i n => if T i n = true then L i n else R i n,
    Primrec.ite (Primrec.eq.comp hT (.const true)) hL hR,fun i hi => ?_⟩
  by_cases ha : A i
  · filter_upwards [ht i hi,hl i ⟨hi,ha⟩] with n hn hx
    rwa [ite_eq_left (hn.mpr ha)]
  filter_upwards [ht i hi,hr i ⟨hi,ha⟩] with n hn hx
  rwa [ite_eq_right (mt hn.mp ha)]

theorem isolated (hg : Isolates.Enumerable g)
    (h : ∀ i, D i → ∃ A, Untailed g i A (pointField (V i)))
    (hi : ∀ i, D i → Cycle.Isolated (V i))
    (ho : Test D (fun i => Characteristic (-V i)))
    (hc : Test D (fun i => Characteristic (V i))) (hn : Nonaccumulation) :
    Predictions D V := by
  apply split ho
  · refine ⟨fun _ _ => (false,false),.const _,fun i h' => ?_⟩
    obtain ⟨A,hA⟩ := h i h'.1
    have hu := hA.cases.2.1 h'.2
    exact Eventually.of_forall fun _ => by
      simp [Correct,hu,show ¬ ODE.LAS (V i) from fun he => hu he.1]
  obtain ⟨T,hT,ht⟩ := hc
  apply split (A := fun i => Characteristic (V i)) ⟨T,hT,fun i hi => ht i hi.1⟩
  · refine ⟨fun _ _ => (true,true),.const _,fun i h' => ?_⟩
    obtain ⟨A,hA⟩ := h i h'.1.1
    have hu := hA.cases.2.2 (hi i h'.1.1) h'.2 h'.1.2
    exact Eventually.of_forall fun _ => by simp [Correct,hu,hu.1]
  exact predictions hg (fun i h' => h i h'.1.1)
    (fun i h' => ⟨hi i h'.1.1,h'.2,h'.1.2⟩) hn

/-- The tests are required only on the branch where they are used. -/
theorem full (hg : Isolates.Enumerable g)
    (h : ∀ i, D i → ∃ A, Untailed g i A (pointField (V i)))
    (ho : Test (fun i => D i ∧ Cycle.Isolated (V i)) (fun i => Characteristic (-V i)))
    (hc : Test (fun i => D i ∧ Cycle.Isolated (V i)) (fun i => Characteristic (V i)))
    (ha : Test (fun i => D i ∧ ¬ Cycle.Isolated (V i)) (fun i => ODE.LS (V i)))
    (hn : Nonaccumulation) : Predictions D V := by
  apply split (test_of_re (isolation hg h))
  · exact isolated hg (fun i hi => h i hi.1) (fun _ hi => hi.2) ho hc hn
  obtain ⟨T,hT,ht⟩ := ha
  refine ⟨fun i n => (T i n,false),Primrec.pair hT (.const false),fun i hi => ?_⟩
  obtain ⟨A,hA⟩ := h i hi.1
  filter_upwards [ht i hi] with n hn
  exact ⟨hn,by simp [hA.cases.1 hi.2]⟩

end Plane.AlgebraicSeries.Guess
