import Plane.CubeIndexHard
import Plane.CubePadData

/-! # Completeness on the full domain of smooth names in every dimension at least two -/
noncomputable section
namespace Plane.Euler.Cube.Data
open Scalar Rates
open scoped ContDiff

def Classification (C : (ℕ → Prop) → Prop) (D P : ℕ → Prop) :=
  Upper C D P ∧ Hard C D P

theorem smooth_complete (n : ℕ) :
    Classification PiThree (Domain (2+n)) (Holds (n := 2+n) ODE.LS) ∧
    Classification SigmaThree (Domain (2+n)) (Holds (n := 2+n) ODE.LAS) ∧
    Classification PiTwo (Domain (2+n)) (Holds (n := 2+n) ODE.GAS) := by
  obtain ⟨hl,ha,hg⟩ := index_upper (2+n)
  obtain ⟨hp,hq⟩ := local_hard n (fun h => regular_uniform h)
  exact ⟨⟨hl,hp⟩,⟨ha,hq⟩,⟨hg,global_hard n (fun h => transport_uniform h.smooth h.tables)⟩⟩

variable {n : ℕ} {C : (ℕ → Prop) → Prop} {P W : (V n → V n) → Prop}

theorem upper_on (h : Upper C (Domain n) (Holds P)) : Upper C (Holds W) (Holds P) := by
  obtain ⟨A,hA,he⟩ := h
  exact ⟨A,hA,fun e ⟨X,hx,_⟩ => he e ⟨X,hx⟩⟩

theorem hard_on {F : ℕ → V n → V n} {Q : ℕ → Prop}
    (hQ : Index.Complete C Q) (hp : ∀ e, P (F e) ↔ Q e) (hw : ∀ e, W (F e))
    (hu : ∀ i, Uniform (fun e x => F e x i))
    (hs : ∀ e, ContDiff ℝ ∞ (F e)) (hz : ∀ e, F e 0 = 0) :
    Hard C (Holds W) (Holds P) := by
  obtain ⟨v,hv,h⟩ := index hu hs hz
  intro A hA
  obtain ⟨f,hf,ha⟩ := hQ.2 A hA
  exact ⟨v ∘ f,hv.to_comp.comp hf,fun e =>
    ⟨⟨_,h (f e),hw (f e)⟩,(ha e).trans ((hp _).symm.trans ((h _).holds _).symm)⟩⟩

end Plane.Euler.Cube.Data
