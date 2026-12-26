import Plane.CubeIndexUpper
import Plane.CubeConjugacy
import Plane.PadGlobal

/-! # Transfer of uniform lower bounds to the full space of valid names -/
noncomputable section
namespace Plane.Euler.Cube.Data
open Scalar Rates
open Pad (Extra)
open scoped ContDiff
variable {n : ℕ}

theorem hard_of_uniform {F : ℕ → V n → V n}
    {C : (ℕ → Prop) → Prop} {P : (V n → V n) → Prop} {Q : ℕ → Prop}
    (hQ : Index.Complete C Q) (hp : ∀ e, P (F e) ↔ Q e)
    (hu : ∀ i, Uniform (fun e x => F e x i))
    (hs : ∀ e, ContDiff ℝ ∞ (F e)) (hz : ∀ e, F e 0 = 0) :
    Hard C (Domain n) (Holds P) := by
  obtain ⟨v,hv,h⟩ := index hu hs hz
  intro A hA
  obtain ⟨f,hf,ha⟩ := hQ.2 A hA
  exact ⟨v ∘ f,hv.to_comp.comp hf,fun e =>
    ⟨⟨_,h (f e)⟩,(ha e).trans ((hp _).symm.trans ((h _).holds _).symm)⟩⟩

theorem transport_zero {F : Net.Pt × Extra n → Net.Pt × Extra n} (h : F 0 = 0) :
    transport F 0 = 0 := by simp [transport,h]

theorem regular_zero {F : ℕ → ℂ × Extra n → ℂ × Extra n} (h : Pad.Regular F) (e : ℕ) :
    transport (Pad.cartesian (F e)) 0 = 0 := by
  apply transport_zero
  apply (complexBlocks n).injective
  rw [cartesian_blocks,map_zero,(h.sole e 0).mpr rfl]

theorem local_hard (n : ℕ)
    (hu : ∀ {F : ℕ → ℂ × Extra n → ℂ × Extra n}, Pad.Regular F →
      ∀ i, Uniform (fun e z => transport (Pad.cartesian (F e)) z i)) :
    Hard PiThree (Domain (2+n)) (Holds (n := 2+n) ODE.LS) ∧
    Hard SigmaThree (Domain (2+n)) (Holds (n := 2+n) ODE.LAS) := by
  obtain ⟨F,G,hF,hG,h₁,h₂,_⟩ := Pad.local_dimensions n
  exact ⟨hard_of_uniform (F := fun e => transport (Pad.cartesian (F e))) h₁
      (fun _ => cartesian_ls _) (hu hF)
      (fun e => transport_smooth (cartesian_smooth (hF.smooth e))) (regular_zero hF),
    hard_of_uniform (F := fun e => transport (Pad.cartesian (G e))) h₂
      (fun _ => cartesian_las _) (hu hG)
      (fun e => transport_smooth (cartesian_smooth (hG.smooth e))) (regular_zero hG)⟩

theorem global_hard (n : ℕ)
    (hu : ∀ {F : ℕ → Net.Pt × Extra n → Net.Pt × Extra n}, Pad.EscapeData F →
      ∀ i, Uniform (fun e z => transport (F e) z i)) :
    Hard PiTwo (Domain (2+n)) (Holds (n := 2+n) ODE.GAS) := by
  obtain ⟨F,h⟩ := Pad.gas_dimensions n
  exact hard_of_uniform (F := fun e => transport (F e)) h.complexity (fun _ => transport_gas _)
    (hu h) (fun e => transport_smooth (h.smooth e))
    (fun e => transport_zero ((h.sole e 0).mpr rfl))

end Plane.Euler.Cube.Data
