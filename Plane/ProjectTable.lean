import Plane.ProjectTableCode
import Plane.ProjectTableTests
import Plane.ProjectLocalDecision

/-! # Finite algebraic polynomial tables -/
noncomputable section
namespace Plane.AlgebraicSeries
open Search Return.Predictor Filter Evolution.PolynomialChart

theorem table_isolation (d : ℕ) : ComputablePred (fun e => Cycle.Isolated (tableField d e)) :=
  table_isolation_of_sections d Isolates.Level.Project.section_decision

theorem isolated_bound (u : Hilbert16.ODE.Uniform) (d : ℕ) :
    ∃ B, IsolatedTables d B :=
  isolated_table_uniform (table_isolation d) u

theorem all_bound (u : Hilbert16.ODE.Uniform) (d : ℕ) :
    ∃ B, DecidesOn (fun e => ¬ Cycle.Isolated (tableField d e))
      (fun e => ODE.LS (tableField d e)) → AllTables d B := by
  obtain ⟨B,hB⟩ := table_uniform u d
  exact ⟨B,fun h => all_tables_of_decisions (table_isolation d) h hB⟩

def AsymptoticTables (d B : ℕ) :=
  ∃ G : ℕ → ℕ → Bool, Computable₂ G ∧ ∀ e,
    (∀ᶠ n in atTop, G e n = true ↔ ODE.LAS (tableField d e)) ∧
    {n | G e n ≠ G e (n+1)}.Finite ∧ {n | G e n ≠ G e (n+1)}.ncard ≤ 1 + B

theorem asymptotic_bound (u : Hilbert16.ODE.Uniform) (d : ℕ) :
    ∃ B, AsymptoticTables d B := by
  classical
  obtain ⟨B,G,hG,hp⟩ := isolated_bound u d
  let S (e n : ℕ) := if Cycle.Isolated (tableField d e) then (G e n).2 else false
  have hs : Computable₂ S := by
    have hc := Computable.cond ((table_isolation d).decide.comp (Computable.fst (β := ℕ)))
      (Computable.snd.comp hG) (Computable.const false)
    simpa [S,Computable₂,Function.uncurry] using hc
  refine ⟨B,S,hs,fun e => ?_⟩
  obtain ⟨ht,hf,hb⟩ := hp e
  have hsub : {n | S e n ≠ S e (n+1)} ⊆ Changes (G e) := by
    intro n hn he
    apply hn
    simp only [S,he]
  refine ⟨?_,hf.subset hsub,(Set.ncard_le_ncard hsub hf).trans hb⟩
  by_cases hi : Cycle.Isolated (tableField d e)
  · filter_upwards [ht hi] with n hn
    simpa [S,hi] using hn.2
  have hx := nonisolated (F := tableField d e) (raw_regular _ _).locallyLipschitz hi
  exact Eventually.of_forall fun n => by simp [S,hi,hx]

end Plane.AlgebraicSeries
