import Plane.CubeTaylorOracle
import Plane.PadGlobal

/-! # Exact Taylor inputs, arbitrary dimension at least two

The coefficient and cutoff graphs can fail to terminate off their
promised domain. On valid inputs the finite prefixes and an absolute
tail estimate provide all the data for the Euler tests.
-/
noncomputable section
namespace Plane.Pad.Power
open Euler Scalar Rates
variable {n : ℕ} {p : Program n}

/-- The common oracle, using a rational grid in product coordinates. -/
theorem routines (p : Program n) :
    ∃ r : Routines, ∀ e A F, ExactName p e A F → Valid (grid n) r e F := by
  obtain ⟨V,hv,he⟩ := prefix_eval n
  exact ⟨_,fun _ _ _ h => h.valid hv he⟩

theorem upper {D : ℕ → Prop} {X : ℕ → Space n → Space n}
    (h : ∀ e, D e → ∃ A, ExactName p e A (X e)) (hz : ∀ e, D e → X e 0 = 0) :
    Upper PiThree D (fun e => ODE.LS (X e)) ∧ Upper SigmaThree D (fun e => ODE.LAS (X e)) ∧
      Upper PiTwo D (fun e => ODE.GAS (X e)) := by
  obtain ⟨r,hr⟩ := routines p
  apply ode_upper (g := grid n) (p := r) _ hz
  · intro e he
    obtain ⟨A,hA⟩ := h e he
    exact hr e A (X e) hA
  intro e he
  obtain ⟨_,hA⟩ := h e he
  exact hA.locallyLipschitz

theorem universal_upper (n : ℕ) : Upper PiTwo (Domain n) (Stable n) := by
  classical
  have hex (e : ℕ) : ∃ F, Domain n e → Accepts (n := n) e F := by
    by_cases h : Domain n e
    · obtain ⟨F,hF⟩ := h
      exact ⟨F,fun _ => hF⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose X hx using hex
  obtain ⟨P,hP,ht⟩ := (upper (D := Domain n) (X := X) (p := decoder n)
    (fun e he => (hx e he).2) (fun e he => (hx e he).1)).2.2
  exact ⟨P,hP,fun e he => (ht e he).trans (hx e he).stable.symm⟩

theorem gas_complete (n : ℕ) :
    Upper PiTwo (Domain n) (Stable n) ∧ Hard PiTwo (Domain n) (Stable n) :=
  ⟨universal_upper n,taylor_hard n⟩

end Plane.Pad.Power
