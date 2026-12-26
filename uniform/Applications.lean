import Solution
import Plane.GerkoConsequences
import Plane.TableBranches
import Plane.PolynomialGerm

/-! # Applications with the polynomial finiteness theorem supplied by its proof -/

namespace Plane.Uniform
open Plane.Evolution.PolynomialChart Plane.Return.Predictor

/-- The integer B is chosen before the coefficients, section, and sign tests. -/
theorem predictions (d : ℕ) : ∃ B, DegreePrediction d B :=
  polynomial_predictions Hilbert16.ODE.degree_uniform d

open Filter

/-- Monodromic inputs require neither a return section nor a cycle bound. -/
theorem monodromic (d : ℕ) :
    ∃ B : ℕ, ∀ (D : ℕ → Prop) (C : ℕ → ℕ → ℕ → ℂ) (b : ℕ → Evolution ℂ),
      ChooseRay.Names D (fun i => original d (C i)) b (fun i => raw d (C i)) →
      ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
        (∀ᶠ n in atTop, Correct (original d (C e)).LS (original d (C e)).LAS (G e n)) ∧
        (Changes (G e)).Finite ∧ (Changes (G e)).ncard ≤ 1 + B :=
  ChooseRay.Names.polynomial_uniform Hilbert16.ODE.degree_uniform d

/-- The predictor reads a finite table of real algebraic coefficients. -/
theorem table (d : ℕ) : ∃ B, AlgebraicSeries.TablePrediction d B :=
  AlgebraicSeries.table_uniform Hilbert16.ODE.degree_uniform d

/-- Given the preliminary geometric decisions, the same bound holds
over all tables of that degree, including nonisolated equilibria. -/
theorem all_tables (d : ℕ) :
    ∃ B, AlgebraicSeries.TableTests d → AlgebraicSeries.AllTables d B := by
  obtain ⟨B,hB⟩ := table d
  exact ⟨B,fun T => AlgebraicSeries.all_tables T hB⟩

open AlgebraicSeries AlgebraicSeries.Guess Euler.Net in
/-- One procedure covers all monodromic polynomial germs, even without
an input degree, radius of agreement, or convergence bound. -/
theorem unbounded_degree {g : Isolates.Graph} {D : ℕ → Prop} {F : ℕ → ℂ → ℂ}
    (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (F e)))
    (hm : ∀ e, D e → Monodromic (F e))
    (hp : ∀ e, D e → PolynomialAtZero (F e)) :
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      ∀ᶠ n in atTop, Correct (ODE.LS (F e)) (ODE.LAS (F e)) (G e n) :=
  AlgebraicSeries.Guess.polynomial_predictions Hilbert16.ODE.degree_uniform hg h hm hp

/-- The two-pole class has a global center or finitely many isolated cycles. -/
theorem annulus (d : ℕ) (C : ℕ → ℕ → ℂ) (h : Class d C) :
    (∀ x, x ≠ 0 → (original d C).Returns x) ∨
    (((forward d C).Cycle '' (forward d C).Cycles).Finite ∧
      ∀ x ∈ (forward d C).Cycles, (forward d C).IsolatedCycle x) :=
  polynomial_annulus Hilbert16.ODE.degree_uniform d C h

end Plane.Uniform

#print axioms Plane.Uniform.predictions
#print axioms Plane.Uniform.monodromic
#print axioms Plane.Uniform.table
#print axioms Plane.Uniform.all_tables
#print axioms Plane.Uniform.unbounded_degree
#print axioms Plane.Uniform.annulus

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  if env.header.moduleNames.contains `Challenge then
    throwError "The challenge must not be imported"
  for n in [``Plane.Uniform.predictions, ``Plane.Uniform.annulus,
      ``Plane.Uniform.monodromic, ``Plane.Uniform.table, ``Plane.Uniform.all_tables,
      ``Plane.Uniform.unbounded_degree] do
    for dep in ← collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "Unexpected axiom {dep} in {n}"
  logInfo "Checked all polynomial applications with the degree-uniform proof."

/- Cover private lemmas and auxiliaries as well as the named results. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Plane).isPrefixOf mod || (`Scalar).isPrefixOf mod || (`Rates).isPrefixOf mod ||
        (`OAI).isPrefixOf mod do continue
    modules := modules + 1
    for name in data.constNames do
      let deps ← collectAxioms name
      for dep in deps do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected axiom {dep} in {name} from {mod}"
      declarations := declarations + 1
  logInfo m!"Checked {declarations} declarations in {modules} companion modules and SingleFold modules"
