import Plane.FlowSection
import Plane.Search
import Plane.Upper

/-! # Orientation search and the periodic-orbit oracle
This works on any coded family meeting the geometric and effective
hypotheses below. Applying it to rational polynomial syntax also
requires the analytic characteristic-trajectory tests at both poles.
-/
namespace Plane.Orientation
open Evolution Rates Search Classical

variable {E : Type*} [NormedAddCommGroup E]

structure Data (F : ℕ → Evolution E) where
  neg : ℕ → ℕ
  computable_neg : Computable neg
  C : ℕ → Prop
  test : ComputablePred C
  necessary : ∀ i, (F i).GAS → C i
  reversible : ∀ i, C i → Reverses (F i) (F (neg i))
  complete : ∀ i, C i → (F i).ForwardComplete ∧ (F (neg i)).ForwardComplete
  circuits : ∀ i, C i → NoCircuit (F i) (F (neg i))
  sections : ∀ i, C i → (F i).OrderedSections (F (neg i)) ∧
    (F (neg i)).OrderedSections (F i)
  entry : REPred (fun i => ∃ n : ℕ, (F i).Enters 1 1 (n+1))

variable {F : ℕ → Evolution E}

theorem entry_re (h : Observations (fun _ => True) F) :
    REPred (fun i => ∃ n : ℕ, (F i).Enters 1 1 (n+1)) := by
  have hh := Index.project_enumerable (P := fun (p : ℕ × ℕ) t => h.globalEntry p.1 p.2 t)
    h.global_re
  apply REPred.of_eq (Partrec.comp hh (Computable.id.pair (Computable.const 0)) :
    REPred (fun i => ∃ n, h.globalEntry i 0 n))
  intro i
  simp [h.global_spec i trivial]

namespace Data
variable (d : Data F)

/-- Only cycles on inputs passing the two local tests need to be queried. -/
def cycle (i : ℕ) := d.C i ∧ ¬ (F i).Acyclic

def yes (i : ℕ) := if d.C i then ∃ n : ℕ, (F i).Enters 1 1 (n+1) else False
def no (i : ℕ) := if d.C i then ∃ n : ℕ, (F (d.neg i)).Enters 1 1 (n+1) else True

theorem yes_re : REPred d.yes :=
  branch d.test d.entry (ComputablePred.to_re (Computable.computablePred (.const _)))

theorem no_re : REPred d.no :=
  branch d.test (Partrec.comp d.entry d.computable_neg) (ComputablePred.to_re (Computable.computablePred (.const _)))

variable [ProperSpace E]
theorem alternative (i : ℕ) (hi : d.C i) :
    (F i).Acyclic ↔ (F i).GAS ∨ (F (d.neg i)).GAS :=
  (d.reversible i hi).acyclic_iff_gas (d.complete i hi).1 (d.complete i hi).2
    (d.circuits i hi) (d.sections i hi).1 (d.sections i hi).2

theorem cycle_from_gas : Relative d.cycle (fun i => (F i).GAS) := by
  apply two_calls d.test d.computable_neg
  intro i
  by_cases hi : d.C i
  · simp [cycle,hi,d.alternative i hi]
  · simp [cycle,hi]

variable [NormedSpace ℝ E] [Nontrivial E]

theorem rejects (i : ℕ) (hg : (F i).GAS) : ¬ d.no i := by
  have hi := d.necessary _ hg
  rw [no,ite_eq_left hi]
  rintro ⟨n,hn⟩
  exact (d.reversible _ hi).not_backward_entry hg (by positivity) hn

theorem answers (i : ℕ) (h : ¬ d.cycle i) :
    (d.yes i ↔ (F i).GAS) ∧ (d.no i ↔ ¬ (F i).GAS) := by
  by_cases hi : d.C i
  · have ha : (F i).Acyclic := Classical.byContradiction fun hn => h ⟨hi,hn⟩
    have hor := (d.alternative i hi).mp ha
    refine ⟨by rw [yes,ite_eq_left hi]; exact ((d.reversible i hi).orientation hor).symm,
      fun hr hg => d.rejects i hg hr,fun hn => ?_⟩
    rw [no,ite_eq_left hi]
    exact gas_enters_unit (hor.resolve_left hn)
  · simp [yes,no,hi,mt (d.necessary i) hi]

include d in
theorem promised : DecidesOn (fun i => (F i).Acyclic) (fun i => (F i).GAS) :=
  race d.yes_re d.no_re fun i h => d.answers i fun hc => hc.2 h

theorem gas_from_cycle : Relative (fun i => (F i).GAS) d.cycle :=
  reject_oracle (race d.yes_re d.no_re d.answers)
    (fun _ h hg => h.2 hg.acyclic)

include d in
theorem negative : ∃ P, REPred P ∧ ∀ i, ¬ (F i).GAS ↔ P i ∨ ¬ (F i).Acyclic := by
  refine ⟨d.no,d.no_re,fun i => ⟨fun h => or_iff_not_imp_right.mpr fun ha =>
    (d.answers i fun hc => ha hc.2).2.mpr h,?_⟩⟩
  exact fun h hg => h.elim (d.rejects i hg) (fun hn => hn hg.acyclic)

end Data
end Plane.Orientation
