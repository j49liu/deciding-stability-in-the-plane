import Plane.CubeIndexResult
import Plane.CubePadEscape

/-! # Completeness on the restricted domains in Corollaries 3.5 and 5.2 -/
noncomputable section
namespace Plane.Euler.Cube.Data
open Scalar Rates

/-- Smooth fields having every local Gevrey bound of order greater
than one, a unique zero and complete solutions. -/
theorem local_complete (n : ℕ) :
    Classification PiThree (Holds (n := 2+n) Regular) (Holds (n := 2+n) ODE.LS) ∧
    Classification SigmaThree (Holds (n := 2+n) Regular) (Holds (n := 2+n) ODE.LAS) := by
  obtain ⟨hl,ha,_⟩ := index_upper (2+n)
  obtain ⟨F,G,hF,hG,h₁,h₂,_⟩ := Pad.local_dimensions n
  refine ⟨⟨upper_on hl,?_⟩,⟨upper_on ha,?_⟩⟩
  · exact hard_on (F := fun e => transport (Pad.cartesian (F e))) h₁
      (fun _ => cartesian_ls _) (regular_transport hF) (regular_uniform hF)
      (fun e => (regular_transport hF e).smooth) (regular_zero hF)
  · exact hard_on (F := fun e => transport (Pad.cartesian (G e))) h₂
      (fun _ => cartesian_las _) (regular_transport hG) (regular_uniform hG)
      (fun e => (regular_transport hG e).smooth) (regular_zero hG)

/-- Complete acyclic fields with a unique zero and derivative −10I. -/
theorem global_complete (n : ℕ) :
    Classification PiTwo (Holds (n := 2+n) EscapePromises) (Holds (n := 2+n) ODE.GAS) := by
  obtain ⟨F,h⟩ := Pad.gas_dimensions n
  refine ⟨upper_on (index_upper (2+n)).2.2,?_⟩
  exact hard_on (F := fun e => transport (F e)) h.complexity
    (fun _ => transport_gas _) (escape_transport h) (transport_uniform h.smooth h.tables)
    (fun e => (escape_transport h e).smooth) (fun e => transport_zero ((h.sole e 0).mpr rfl))

end Plane.Euler.Cube.Data
