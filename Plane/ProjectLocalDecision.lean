import Plane.ProjectLocalComplete
import Plane.ProjectLocalCheck

/-! # Deciding eventual nonvanishing over an open radial interval -/
noncomputable section
namespace Plane.Isolates.Level.Project
open Euler

theorem section_decision : ComputablePred Section := by
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  constructor
  · apply (localCheck_re true).of_eq
    intro p
    refine ⟨LocalCheck.yes,fun h => ?_⟩
    rcases alternatives p with he|hy|hn
    · exact (he.no h).elim
    · exact hy
    exact (hn.no h).elim
  apply (either edge_re (localCheck_re false)).of_eq
  intro p
  refine ⟨fun h => h.elim Edge.no LocalCheck.no,fun h => ?_⟩
  rcases alternatives p with he|hy|hn
  · exact .inl he
  · exact (h hy.yes).elim
  exact .inr hn

end Plane.Isolates.Level.Project
