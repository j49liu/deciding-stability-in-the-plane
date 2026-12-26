import Plane.PoleProjectSound
import Plane.PoleProjectEnumRE
import Plane.PoleProjectWitness

/-! # A decision on the entire punctured strip -/
noncomputable section
namespace Plane.Isolates.Level.Project

theorem nonzero_re :
    REPred (fun p : Code => ∀ t : ℝ, t ≠ 0 → ∀ u ∈ unit, run p t u ≠ 0) :=
  certificate_re.of_eq fun p => ⟨Certificate.sound,fun h => ((real_iff p).mp h).certificate⟩

theorem zero_re :
    REPred (fun p : Code => ∃ t : ℝ, t ≠ 0 ∧ ∃ u ∈ unit, run p t u = 0) := by
  apply witness_re.of_eq
  intro p
  have hh := not_congr (real_iff p)
  unfold Safe at hh
  push Not at hh
  exact hh.symm

end Plane.Isolates.Level.Project
