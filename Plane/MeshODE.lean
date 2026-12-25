import Plane.MeshUpper
import Plane.OscMaximal

/-! # The three bounds on integral curves of locally Lipschitz ODEs -/
namespace Plane.Euler
open Scalar Rates LocalFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] {F : E → E}

theorem model (hf : LocallyLipschitz F) (hz : F 0 = 0) :
    ∃ f : Evolution E, Traces f F ∧ ODE.Realizes f F :=
  ⟨evolution_lip hf hz,fun _ _ _ h => solves_lip hf h,realizes_lip hf hz⟩

theorem ode_upper {D : ℕ → Prop} {X : ℕ → E → E} {g : Grid E} {p : Routines}
    (hF : ∀ e, D e → LocallyLipschitz (X e)) (hz : ∀ e, D e → X e 0 = 0)
    (hv : ∀ e, D e → Valid g p e (X e)) :
    Upper PiThree D (fun e => ODE.LS (X e)) ∧ Upper SigmaThree D (fun e => ODE.LAS (X e)) ∧
      Upper PiTwo D (fun e => ODE.GAS (X e)) := by
  classical
  have he (e : ℕ) : ∃ f : Evolution E, D e → Traces f (X e) ∧ ODE.Realizes f (X e) := by
    by_cases h : D e
    · obtain ⟨f,hf⟩ := model (hF e h) (hz e h)
      exact ⟨f,fun _ => hf⟩
    · exact ⟨evolution_lip (F := fun _ => 0) (show ContDiff ℝ 1 (fun _ : E => (0:E)) from contDiff_const).locallyLipschitz rfl,
        fun hd => (h hd).elim⟩
  choose f hf using he
  obtain ⟨⟨A,hA,a⟩,⟨B,hB,b⟩,⟨C,hC,c⟩⟩ := upper (f := f) (fun e h => (hf e h).1) hv
  exact ⟨⟨A,hA,fun e h => (a e h).trans (hf e h).2.ls⟩,
    ⟨B,hB,fun e h => (b e h).trans (hf e h).2.las⟩,
    ⟨C,hC,fun e h => (c e h).trans (hf e h).2.gas⟩⟩

end Plane.Euler
