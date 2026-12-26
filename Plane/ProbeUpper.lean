import Plane.ProbeDetection

/-! # Stability with hyperbolic cycles, from a single name of the forward field

The point and box routines need work only on valid inputs. In particular
there is no oracle for computing a first return or its derivative.
-/
noncomputable section
namespace Plane.Probe
open Euler.Net LocalFlow Scalar

structure Data (D : ℕ → Prop) (F : ℕ → ℂ → ℂ) where
  lip : ∀ e, D e → LocallyLipschitz (F e)
  zero : ∀ e, D e → F e 0 = 0
  o : Oracle
  valid : ∀ e, D e → Accurate o e (pointField (F e))

variable {D : ℕ → Prop} {F : ℕ → ℂ → ℂ}
namespace Data
variable (s : Data D F)

open Classical in
def flow (e : ℕ) : Evolution ℂ :=
  if h : D e then evolution_lip (s.lip e h) (s.zero e h)
  else evolution_lip (F := fun _ => 0) (show ContDiff ℝ 1 (fun _ : ℂ => (0:ℂ)) from
    contDiff_const).locallyLipschitz rfl

open Classical in
def reverse (e : ℕ) : Evolution ℂ :=
  if h : D e then evolution_lip (F := -F e) (s.lip e h).neg (by simp [s.zero e h])
  else s.flow e

theorem eq (e : ℕ) (he : D e) :
    s.flow e = evolution_lip (s.lip e he) (s.zero e he) := by simp [flow,he]

theorem system : System (fun e _ => D e) s.flow F := by
  refine ⟨s.o,id,Primrec.id,fun e _ he => ⟨s.valid e he,?_⟩⟩
  rw [s.eq e he]
  exact evolution_solves_lip (s.lip e he) (s.zero e he)

theorem reverses (e : ℕ) (he : D e) : (s.flow e).Reverses (s.reverse e) := by
  rw [s.eq e he,reverse,dite_eq_left he]
  exact reverses_lip (s.lip e he) (s.zero e he)

theorem exits :
    ∃ A, Enumerable A ∧ ∀ e, D e → ∀ n, A e n ↔ Cycle.ExitTest (s.reverse e) n := by
  apply s.system.backward_exit
  intro e he
  rw [reverse,dite_eq_left he]
  exact evolution_solves_lip (s.lip e he).neg _

theorem realizes (e : ℕ) (he : D e) : ODE.Realizes (s.flow e) (F e) := by
  rw [s.eq e he]
  exact realizes_lip (s.lip e he) (s.zero e he)

theorem local_upper (hi : ∀ e, D e → Cycle.Isolated (F e))
    (hp : ∀ e, D e → Cycle.SmallHyperbolic (s.flow e) (F e)) :
    Upper PiTwo D (fun e => ODE.LS (F e)) ∧
    Upper Index.Difference D (fun e => ODE.LAS (F e)) := by
  obtain ⟨_,he,hE⟩ := s.exits
  obtain ⟨_,hh,hH⟩ := s.system.small
  obtain ⟨⟨A,hA,a⟩,⟨B,hB,b⟩⟩ := Cycle.local_upper s.system.continuous s.system.solves
    s.reverses hi hp he hh hE hH
  exact ⟨⟨A,hA,fun e h => (a e h).trans (s.realizes e h).ls⟩,
    ⟨B,hB,fun e h => (b e h).trans (s.realizes e h).las⟩⟩

theorem no_small (hi : ∀ e, D e → Cycle.Isolated (F e))
    (hp : ∀ e, D e → ¬(s.flow e).SmallCycles) :
    Upper PiTwo D (fun e => ODE.LS (F e)) ∧ Upper PiTwo D (fun e => ODE.LAS (F e)) := by
  obtain ⟨_,he,hE⟩ := s.exits
  obtain ⟨⟨A,hA,a⟩,⟨B,hB,b⟩⟩ := Cycle.acyclic_upper s.system.continuous s.system.solves
    s.reverses hi hp he hE
  exact ⟨⟨A,hA,fun e h => (a e h).trans (s.realizes e h).ls⟩,
    ⟨B,hB,fun e h => (b e h).trans (s.realizes e h).las⟩⟩

theorem global_upper (hz : ∀ e, D e → ∀ z, z ≠ 0 → F e z ≠ 0)
    (hs : ∀ e, D e → ODE.LS (F e))
    (hb : ∀ e, D e → ∀ x, ∃ R, ∀ t ≥ 0, (s.flow e).live x t → ‖(s.flow e).run x t‖ ≤ R)
    (hp : ∀ e, D e → ∀ x, x ≠ 0 → (s.flow e).Returns x →
      Cycle.Hyperbolic (s.flow e) (F e) x) :
    Upper (fun p => REPred (fun i => ¬ p i)) D (fun e => ODE.GAS (F e)) := by
  obtain ⟨_,ha,hA⟩ := s.system.any
  obtain ⟨A,hA,a⟩ := Cycle.global_upper s.system.continuous s.system.solves
    s.reverses hz (fun e h => (s.realizes e h).ls.mpr (hs e h)) hb hp ha hA
  exact ⟨A,hA,fun e h => (a e h).trans (s.realizes e h).gas⟩

end Data
end Plane.Probe
