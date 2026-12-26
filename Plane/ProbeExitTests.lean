import Plane.ProbeExitSphere
import Plane.ProbeSigns

/-! # Positive tests for rational escape times on the unit circle -/

namespace Plane.Probe.Exit
open Euler Euler.Net Scalar Numeric
open Escape (coords)

variable {α : Type} [Primcodable α] {D : Region α} {f : α → Evolution ℂ}
    {q t : α → Ratio} {n : α → ℕ}

theorem known_number (hq : Primrec q) : Known D (fun a _ => number (q a)) :=
  (Known.const (rat_pr.comp (Primrec.fst.comp hq) (Primrec.snd.comp hq))).eq
    (fun _ _ => rat_val _ _)

theorem known_start (hq : Primrec q) :
    K D (fun a u => number (q a) • coords.symm u) := by
  have h := known_number (D := D) hq
  simp only [K,Complex.smul_re,Complex.smul_im,smul_eq_mul,coord_re',coord_im']
  exact ⟨h.mul (Known.coord 0),h.mul (Known.coord 1)⟩

theorem reach_of_query (hq : Primrec q) (ht : Primrec t)
    (h : Tested D (fun a u => (f a).live (number (q a) • coords.symm u) (number (t a))) ∧
      K (fun a u => D a u ∧ (f a).live (number (q a) • coords.symm u) (number (t a)))
        (fun a u => (f a).run (number (q a) • coords.symm u) (number (t a)))) :
    Tested D (fun a u => Reach (f a) (number (q a)) u (t a)) := by
  have h₂ : Known D (fun a _ => 2*number (q a)) :=
    ((known_number hq).add (known_number hq)).eq (fun _ _ => (two_mul _).symm)
  have hsq : Known D (fun a _ => (2*number (q a))^2) :=
    (h₂.mul h₂).eq (fun _ _ => (sq _).symm)
  exact (known_number ht).pos.and
    (h.1.guard ((hsq.weaken (fun _ _ hv => hv.1)).lt h.2.normSq))

theorem check_of_reach (hq : Primrec q) (hn : Primrec n)
    (h : Tested (fun z : α × Ratio => D z.1)
      (fun z u => Reach (f z.1) (number (q z.1)) u z.2)) :
    Tested D (fun a u => Check (f a) (number (q a)) (n a) u) := by
  have ht := Tested.exists_ (D := D)
    (R := fun a t u => Reach (f a) (number (q a)) u t) h
  have hu : K D (fun _ x => coords.symm x) := ⟨Known.coord 0,Known.coord 1⟩
  have hb : Known D (fun a _ => 1/((n a:ℝ)+1)) :=
    (Known.const (rat_pr.comp (.const 1) (Primrec.succ.comp hn))).eq (fun _ _ => by simp)
  have hp := known_number (D := D) hq
  exact hp.pos.and ((hp.lt hb).and ((hu.normSq.ne Known.one).or ht))

abbrev Index := (ℕ × ℕ) × Ratio

theorem enumerable_of_check {D : ℕ → Prop} {f : ℕ → Evolution ℂ}
    (h : Tested (UnitDomain (fun z : Index => D z.1.1))
      (fun z u => Check (f z.1.1) (number z.2) z.1.2 u)) :
    ∃ A, Enumerable A ∧ ∀ e, D e → ∀ n, A e n ↔ Cycle.ExitTest (f e) n := by
  obtain ⟨T,hT,hs⟩ := h.compact
  have hA : REPred (fun z : ℕ × ℕ => ∃ q : Ratio, T (z,q)) := enum_exists hT
  refine ⟨fun e n => ∃ q, T ((e,n),q),hA,fun e he n => ?_⟩
  rw [← exit_iff]
  exact exists_congr fun q => hs ((e,n),q) he

end Plane.Probe.Exit
