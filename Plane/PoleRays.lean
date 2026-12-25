import Plane.ChordOrder
import Plane.PoleRaysAnalytic
import Plane.PoleRaysClock

/-!
# The two poles of a polynomial vector field

The underlying field is a finite sum of binary forms with no constant
term. No bound on the degree, coefficient size or number of connections
is used. The raw maximal flow can be incomplete. Only the two flows
after the positive change of speed need to be complete.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart
open Plane.Transverse Plane.LocalFlow

variable (d : ℕ) (C : ℕ → ℕ → ℂ)

def original := evolution (raw_regular d C) (raw_zero d C)
def negative := evolution (F := -raw d C) (raw_regular d C).neg (by simp [raw_zero])

def Unique : Prop := ∀ z, z ≠ 0 → raw d C z ≠ 0

/-- The two pole tests refer to the complete flow in the scaled chart. -/
def Class : Prop := Unique d C ∧ PoleTests (forward d C) (backward d C)

theorem retiming : (original d C).SameOrbits (forward d C) ∧
    ∀ x, (original d C).Returns x ↔ (forward d C).Returns x :=
  speed_change (raw_regular d C).locallyLipschitz (raw_zero d C)
    (regular d C).locallyLipschitz (zero d C)
    (continuous_iff_continuousAt.mpr fun z => (analytic_speed d z).continuousAt)
    (speed_pos d) (fun _ => rfl)

theorem retiming_neg : (negative d C).SameOrbits (backward d C) :=
  (speed_change (F := -raw d C) (G := -field d C)
    (raw_regular d C).neg.locallyLipschitz (by simp [raw_zero])
    (regular d C).neg.locallyLipschitz (by simp [zero])
    (continuous_iff_continuousAt.mpr fun z => (analytic_speed d z).continuousAt)
    (speed_pos d) (fun z => by simp [field,plane,raw])).1

theorem acyclic : (original d C).Acyclic ↔ (forward d C).Acyclic := by
  simp only [Acyclic,(retiming d C).2]

theorem necessary (h : (forward d C).GAS) : Class d C := by
  refine ⟨?_,(reverse d C).gas_pole_tests h⟩
  intro z hz he
  have hf : field d C z = 0 := (plane_eq_zero_iff _ _ _).mpr he
  have ha : Arc (field d C) z 1 (fun _ => z) :=
    ⟨rfl,fun u _ => by rw [hf]; exact hasDerivAt_const u _⟩
  exact h.acyclic z hz ⟨1,one_pos,⟨_,ha⟩,ha.value (regular d C).locallyLipschitz⟩

theorem rays : CircuitRays (forward d C) (backward d C) :=
  Pole.circuit_rays crossing_order (G := -field d C) (binary_charts C d 0).1.neg
    (analytic_inversion d C) (reverse d C) (complete_forward d C) (complete_backward d C)
    (solves_forward d C) (solves_backward d C)

theorem no_circuit (h : Class d C) : NoCircuit (forward d C) (backward d C) :=
  h.2.noCircuit (reverse d C) (complete_forward d C) (complete_backward d C) (rays d C)

theorem sections (h : Unique d C) :
    (forward d C).OrderedSections (backward d C) ∧
    (backward d C).OrderedSections (forward d C) := by
  have hz : ∀ z, z ≠ 0 → field d C z ≠ 0 :=
    fun z h' => mt (plane_eq_zero_iff _ _ _).mp (h z h')
  exact ⟨ordered crossing_order (regular d C).continuous hz (complete_forward d C) (complete_backward d C)
      (reverse d C) (solves_forward d C),
    ordered crossing_order (regular d C).continuous.neg (fun z h' => neg_ne_zero.mpr (hz z h'))
      (complete_backward d C) (complete_forward d C) (reverse d C).symm (solves_backward d C)⟩

/-- Every regular orbit runs between the poles in the same direction. -/
theorem poles (h : Class d C) (ha : (original d C).Acyclic) :
    ((forward d C).GAS ∧ ∀ x, x ≠ 0 → (forward d C).Inward (backward d C) x) ∨
    ((backward d C).GAS ∧ ∀ x, x ≠ 0 → (backward d C).Inward (forward d C) x) :=
  (reverse d C).two_poles_of_sections (complete_forward d C) (complete_backward d C)
    (no_circuit d C h) (sections d C h.1).1 (sections d C h.1).2
    ((acyclic d C).mp ha)

/-- The alternative for the original maximal polynomial flows. -/
theorem alternative (h : Class d C) :
    (original d C).Acyclic ↔ (original d C).GAS ∨ (negative d C).GAS := by
  rw [acyclic,(retiming d C).1.gas,(retiming_neg d C).gas]
  exact (reverse d C).acyclic_iff_gas (complete_forward d C) (complete_backward d C)
    (no_circuit d C h) (sections d C h.1).1 (sections d C h.1).2

/-- On the no-return promise the two local tests and one
compact entry determine the answer. -/
theorem orientation (ha : (original d C).Acyclic) :
    (original d C).GAS ↔ Class d C ∧ ∃ n : ℕ, (forward d C).Enters 1 1 (n+1) := by
  rw [(retiming d C).1.gas]
  refine ⟨fun h => ⟨necessary d C h,gas_enters_unit h⟩,?_⟩
  rintro ⟨h,he⟩
  exact ((reverse d C).orientation ((poles d C h ha).imp And.left And.left)).mpr he

end Plane.Evolution.PolynomialChart
