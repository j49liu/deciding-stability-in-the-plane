import Plane.ProbeExitTests
import Plane.ProbeExitNeg
import Plane.ProbeQuery

/-! # Enumerating the backward exit test from a name for the forward field -/

namespace Plane.Probe
open Scalar

variable {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}

theorem System.exit_enumerable (s : System (fun e _ => D e) f F) :
    ∃ A, Enumerable A ∧ ∀ e, D e → ∀ n, A e n ↔ Cycle.ExitTest (f e) n := by
  have hi : Primrec (fun z : Exit.Index => z.1.1) := Primrec.fst.comp .fst
  have hs : System (UnitDomain (fun z : Exit.Index => D z.1.1))
      (fun z => f z.1.1) (fun z => F z.1.1) :=
    (s.precomp hi).weaken (fun _ _ h => h.1)
  refine Exit.enumerable_of_check (Exit.check_of_reach .snd (Primrec.snd.comp .fst) ?_)
  have hq : Primrec (fun z : Exit.Index × Exit.Ratio => z.1.2) := Primrec.snd.comp .fst
  have ht : Primrec (fun z : Exit.Index × Exit.Ratio => z.2) := .snd
  apply Exit.reach_of_query hq ht
  exact (hs.precomp .fst).run (Exit.known_start hq) (Exit.known_number ht)
    (fun _ _ _ => Exit.nonneg _)

theorem System.backward_exit (s : System (fun e _ => D e) f F)
    (hb : ∀ e, D e → (b e).Solves (-F e)) :
    ∃ A, Enumerable A ∧ ∀ e, D e → ∀ n, A e n ↔ Cycle.ExitTest (b e) n :=
  (s.reverse (b := b) (fun e _ he => hb e he)).exit_enumerable

end Plane.Probe
