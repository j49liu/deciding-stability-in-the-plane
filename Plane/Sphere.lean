import Plane.SphereEntry
import Plane.FoliateStability
import Plane.SmoothDataUpper

/-! # Orientation for smooth flows on a sphere with two analytic poles

The input consists of ordinary approximations and bounds in the
southern chart, and exact algebraic Taylor coefficients at both poles.
No tail bounds or germ radii are used by the characteristic searches.
-/
noncomputable section
namespace Plane.Sphere
open Evolution Euler Euler.Net AlgebraicSeries Search

variable {D : ℕ → Prop} {F : ℕ → ℂ → ℂ} {g h : Isolates.Graph}

theorem decide {o : Oracle} (hp : ∀ e, D e → Charts (F e))
    (ho : ∀ e, D e → Accurate o e (pointField (F e)))
    (hg : Isolates.Enumerable g) (hh : Isolates.Enumerable h)
    (hs : ∀ e, D e → ∃ A, Guess.Untailed g e A (pointField (F e)))
    (hn : ∀ e, D e → ∃ A, Guess.Untailed h e A (pointField (invField (-F e)))) :
    DecidesOn D (fun e => ODE.GAS (F e)) := by
  have hi (e : ℕ) (he : D e) : Cycle.Isolated (-F e) := (hp e he).isolated.neg
  have hj (e : ℕ) (he : D e) := (hp e he).isolated_north
  obtain ⟨P,hP,hP'⟩ := Guess.characteristic_search (Foliate.reverseGraph_re hg)
    (Guess.time_reversal hs) hi false
  obtain ⟨Q,hQ,hQ'⟩ := Guess.characteristic_search hh hn hj false
  obtain ⟨U,hU,hU'⟩ := Guess.characteristic_search (Foliate.reverseGraph_re hg)
    (Guess.time_reversal hs) hi true
  obtain ⟨V,hV,hV'⟩ := Guess.characteristic_search hh hn hj true
  refine race (both (both hP hQ) (entry_re o)) (either (either hU hV) (entry_re o.neg)) ?_
  intro e he
  rw [hP' e he,hQ' e he,hU' e he,hV' e he]
  exact orientation (hp e he) ((Guess.analytic_data hs).2 e he)
    ((Guess.analytic_data hn).2 e he) (ho e he)

/-- Effective mixed derivative tables in the southern chart supply the
finite-time observations for both directions of time. -/
theorem smooth {s : Fin 2 → Approx.Data.Source} (hp : ∀ e, D e → Charts (F e))
    (ho : ∀ e, D e → ∀ i, Approx.Data.Good (s i) e (fun x => pointField (F e) x i))
    (hg : Isolates.Enumerable g) (hh : Isolates.Enumerable h)
    (hs : ∀ e, D e → ∃ A, Guess.Untailed g e A (pointField (F e)))
    (hn : ∀ e, D e → ∃ A, Guess.Untailed h e A (pointField (invField (-F e)))) :
    DecidesOn D (fun e => ODE.GAS (F e)) := by
  refine decide (o := Approx.Data.oracle s) hp (fun e he => ?_) hg hh hs hn
  exact Approx.Data.accurate (ho e he)
    (Escape.coords.contDiff.comp ((hp e he).south.comp Escape.coords.symm.contDiff))

end Plane.Sphere
