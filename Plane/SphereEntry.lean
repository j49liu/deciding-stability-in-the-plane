import Plane.SphereNorth
import Plane.ProbeExitNeg
import Plane.ProbeEither

/-! # Determining the orientation by strict entry into a rational square -/
noncomputable section
namespace Plane.Sphere
open Escape (coords)
open Evolution Euler Euler.Net AlgebraicSeries Filter Topology

def entry (o : Oracle) (e : ℕ) :=
  ∃ n : ℕ, Entry grid (routines o) e 1 1 0 (n+1)

theorem entry_re (o : Oracle) : REPred (entry o) := by
  have hg := Index.project_enumerable
    (P := fun p : ℕ × ℕ => fun t => Entry grid (routines o) p.1 (p.2+1) 1 p.2 (t+1))
    (global_re grid (routines o))
  exact Partrec.comp hg (Computable.id.pair (.const 0))

variable {o : Oracle} {F : ℂ → ℂ} {f b : Evolution ℂ} {e : ℕ}

theorem entry_iff (hf : f.Solves F) (ho : Accurate o e (pointField F)) :
    entry o e ↔ ∃ n : ℕ, (pointFlow f).Enters 1 1 (n+1) := by
  apply exists_congr
  intro n
  simpa using entry_spec (point_traces hf) (valid ho) 1 1 0 (n+1) one_pos

theorem square_gas (h : f.GAS) : (pointFlow f).GAS := by
  constructor
  · intro ε hε
    obtain ⟨δ,hδ,ht⟩ := h.1 ε hε
    refine ⟨δ/2,half_pos hδ,fun x hx t h₀ => ?_⟩
    obtain ⟨hl,hb⟩ := ht _ ((norm_uncoords x).trans_lt (by linarith)) t h₀
    exact ⟨hl,(norm_coords _).trans_lt hb⟩
  intro x
  obtain ⟨hl,ht⟩ := h.2 (coords.symm x)
  refine ⟨hl,?_⟩
  simpa only [map_zero] using! (coords.continuous.tendsto 0).comp ht

theorem entry_of_gas (hf : f.Solves F) (ho : Accurate o e (pointField F)) (h : f.GAS) :
    entry o e :=
  (entry_iff hf ho).mpr (gas_enters_unit (square_gas h))

theorem no_entry (hf : f.Solves F) (ho : Accurate o e (pointField F))
    (hr : b.Reverses f) (hb : b.GAS) : ¬ entry o e := by
  intro he
  obtain ⟨n,hn⟩ := (entry_iff hf ho).mp he
  exact (point_reverses hr).not_backward_entry (square_gas hb) (by positivity) hn

theorem orientation (h : Charts F) (hs : AnalyticAt ℝ F 0)
    (hn : AnalyticAt ℝ (invField (-F)) 0) (ho : Accurate o e (pointField F)) :
    ((¬ Characteristic (-F) ∧ ¬ Characteristic (invField (-F))) ∧ entry o e ↔ ODE.GAS F) ∧
    ((Characteristic (-F) ∨ Characteristic (invField (-F))) ∨ entry o.neg e ↔ ¬ ODE.GAS F) := by
  have ho' : Accurate o.neg e (pointField (-F)) := by rw [pointField_neg]; exact ho.neg
  rw [← h.gas]
  constructor
  · constructor
    · rintro ⟨hc,he⟩
      exact (h.alternative hs hn (h.pole_tests_iff.mpr hc)).resolve_right
        (fun hb => no_entry h.forward_solves ho h.reverse.symm hb he)
    intro hg
    exact ⟨h.pole_tests_iff.mp (h.reverse.gas_pole_tests hg),entry_of_gas h.forward_solves ho hg⟩
  constructor
  · intro hu hg
    obtain ⟨h₁,h₂⟩ := h.pole_tests_iff.mp (h.reverse.gas_pole_tests hg)
    exact hu.elim (fun he => he.elim h₁ h₂) (no_entry h.backward_solves ho' h.reverse hg)
  intro hg
  by_cases hc : Characteristic (-F) ∨ Characteristic (invField (-F))
  · exact .inl hc
  have ht := h.pole_tests_iff.mpr (not_or.mp hc)
  exact .inr (entry_of_gas h.backward_solves ho' ((h.alternative hs hn ht).resolve_left hg))

end Plane.Sphere
