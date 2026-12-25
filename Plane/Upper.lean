import Plane.Flow
import Plane.Index

/-!
# Uniform upper bounds for partial flows from finite-time observations

Only positive observations must be enumerable. On invalid input codes their
enumerators may have arbitrary behavior, and the witnessing extension in the
hierarchy is still defined on all natural numbers.
-/
namespace Plane
open Scalar Rates Index

def Upper (C : (ℕ → Prop) → Prop) (D P : ℕ → Prop) : Prop :=
  ∃ Q, C Q ∧ ∀ e, D e → (Q e ↔ P e)

def Hard (C : (ℕ → Prop) → Prop) (D P : ℕ → Prop) : Prop :=
  ∀ Q, C Q → ∃ f : ℕ → ℕ, Computable f ∧ ∀ e, D (f e) ∧ (Q e ↔ P (f e))

variable {E : Type*} [NormedAddCommGroup E]
variable {D : ℕ → Prop} {F : ℕ → Evolution E}

/-- Finite observations used in Section 2. The large balls are indexed
by positive integer radii, and the small ones by reciprocals. -/
structure Observations (D : ℕ → Prop) (F : ℕ → Evolution E) where
  outside : ℕ → ℕ → ℕ → Prop
  globalEntry : ℕ → ℕ → ℕ → Prop
  localEntry : ℕ → ℕ → ℕ → ℕ → Prop
  outside_re : REPred fun z : (ℕ × ℕ) × ℕ => outside z.1.1 z.1.2 z.2
  global_re : REPred fun z : (ℕ × ℕ) × ℕ => globalEntry z.1.1 z.1.2 z.2
  local_re : REPred fun z : ((ℕ × ℕ) × ℕ) × ℕ => localEntry z.1.1.1 z.1.1.2 z.1.2 z.2
  outside_spec : ∀ e, D e → ∀ m k : ℕ,
    outside e m k ↔ (F e).Violates (1/(k+1)) (1/(m+1))
  global_spec : ∀ e, D e → ∀ m t : ℕ,
    globalEntry e m t ↔ (F e).Enters (m+1) (1/(m+1)) (t+1)
  local_spec : ∀ e, D e → ∀ k m t : ℕ,
    localEntry e k m t ↔ (F e).Enters (1/(k+1)) (1/(m+1)) (t+1)

variable (obs : Observations D F)
include obs

theorem ls_upper : Upper PiThree D (fun e => (F e).LS) := by
  let A (z k : ℕ) := obs.outside z.unpair.1 z.unpair.2 k
  have ha : Enumerable A := Partrec.comp obs.outside_re
    ((Computable.unpair.comp .fst).pair .snd)
  refine ⟨fun e => ∀ m, ∃ k, ¬obs.outside e m k,?_,fun e he => ?_⟩
  · refine ⟨_,pi_all ha, fun e => ?_⟩
    simp only [A,Nat.unpair_pair,not_forall,not_exists,not_not]
  · simp only [(F e).ls_iff,obs.outside_spec e he]

variable [ProperSpace E]

theorem gas_upper : Upper PiTwo D (fun e => (F e).GAS) := by
  have h : Enumerable (fun e m => ∃ t, obs.globalEntry e m t) :=
    project_enumerable (P := fun (p : ℕ × ℕ) t => obs.globalEntry p.1 p.2 t) obs.global_re
  refine ⟨_,pi_all h,fun e he => ?_⟩
  simp only [(F e).gas_iff, obs.global_spec e he]

theorem las_upper : Upper SigmaThree D (fun e => (F e).LAS) := by
  let A (z m : ℕ) := ∃ t, obs.localEntry z.unpair.1 z.unpair.2 m t
  have ha : Enumerable A := by
    have h := project_enumerable
      (P := fun (p : (ℕ × ℕ) × ℕ) t => obs.localEntry p.1.1 p.1.2 p.2 t) obs.local_re
    exact Partrec.comp h ((Computable.unpair.comp .fst).pair .snd)
  refine ⟨fun e => ∃ k, ∀ m, A (Nat.pair e k) m,⟨_,pi_all ha,fun _ => Iff.rfl⟩,
    fun e he => ?_⟩
  simp only [A,Nat.unpair_pair,(F e).las_iff,obs.local_spec e he]

end Plane
