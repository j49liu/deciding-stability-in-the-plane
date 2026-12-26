import Plane.FoliateCharacteristic
import Plane.FoliateAttraction

/-!
# Local stability from characteristic decisions

The input presentation needs only the germ. Local attraction is one
sufficient promise. At an isolated equilibrium the promise of at least
one directed orbit, in either time direction, also suffices.
-/
noncomputable section
namespace Plane.AlgebraicSeries.Guess
open Euler.Net Foliate Search Filter Topology
open Escape (coords)

variable {g : Isolates.Graph} {D : ℕ → Prop} {V : ℕ → ℂ → ℂ}

theorem analytic_data (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e))) :
    (∀ e, D e → V e 0 = 0) ∧ ∀ e, D e → AnalyticAt ℝ (V e) 0 := by
  constructor
  · intro e he
    obtain ⟨_,hc⟩ := h e he
    simpa [pointField] using hc.zero
  intro e he
  obtain ⟨A,hc⟩ := h e he
  have ha : AnalyticAt ℝ (pointField (V e)) (coords 0) := by
    rw [map_zero]
    exact Resolve.Expansion.analytic hc.represents
  simpa [Function.comp_def] using
    ((coords.symm.analyticAt _).comp (ha.comp (coords.analyticAt (0:ℂ))))

theorem local_attraction (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (hl : ∀ e, D e → LocallyLipschitz (V e)) (ht : ∀ e, D e → Attraction (V e)) :
    DecidesOn D (fun e => ODE.LS (V e)) ∧ DecidesOn D (fun e => ODE.LAS (V e)) := by
  obtain ⟨hz,ha⟩ := analytic_data h
  have hi := fun e he => (ht e he).isolated (hl e he)
  exact attraction_decisions hl hz ha ht (characteristic hg h hi).1

theorem global_attraction (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (hl : ∀ e, D e → LocallyLipschitz (V e)) (ht : ∀ e, D e → GlobalAttraction (V e)) :
    DecidesOn D (fun e => ODE.LS (V e)) ∧ DecidesOn D (fun e => ODE.LAS (V e)) ∧
      DecidesOn D (fun e => ODE.GAS (V e)) := by
  obtain ⟨hz,ha⟩ := analytic_data h
  have hi := fun e he => (ht e he).local_attraction.isolated (hl e he)
  exact global_decisions hl hz ha ht (characteristic hg h hi).1

theorem off_monodromy (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (hi : ∀ e, D e → Cycle.Isolated (V e))
    (hm : ∀ e, D e → ¬ Monodromic (V e)) :
    DecidesOn D (fun e => ODE.LS (V e)) ∧ DecidesOn D (fun e => ODE.LAS (V e)) := by
  have ht (e : ℕ) (he : D e) : (ODE.LS (V e) ↔ ¬ Characteristic (-V e)) ∧
      (ODE.LAS (V e) ↔ ¬ Characteristic (-V e)) := by
    obtain ⟨A,hA⟩ := h e he
    have hu : ODE.LS (V e) → ¬Characteristic (-V e) := fun hs ho => hA.cases.2.1 ho hs
    have hv : ¬Characteristic (-V e) → ODE.LAS (V e) := fun ho =>
      hA.cases.2.2 (hi _ he) (by_contra fun hc => hm e he ⟨hi _ he,hc,ho⟩) ho
    exact ⟨⟨hu,fun ho => (hv ho).1⟩,⟨fun hs => hu hs.1,hv⟩⟩
  have ho := (characteristic hg h hi).1
  exact ⟨complement_on ho (fun e he => (ht e he).1),complement_on ho (fun e he => (ht e he).2)⟩

end Plane.AlgebraicSeries.Guess
