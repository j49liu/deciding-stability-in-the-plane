import Plane.PadSine

/-! # Unambiguous codes for the additional linear expressions -/
namespace Plane.Pad.Term

variable {n : ℕ}

private theorem extra_axis (t : SineTerm) (i : Fin n) :
    t.code ≠ Nat.pair 1 (2+i.val) := by
  cases t <;> simp [SineTerm.code,Nat.pair_eq_pair]
  omega

private theorem extra_ne (t : SineTerm) (i : Fin n) :
    (base (n := n) t).code ≠ (extra i).code := by
  cases t <;> simp [code,SineTerm.code,Nat.pair_eq_pair,extra_axis]

theorem code_injective : Function.Injective (code (n := n)) := by
  intro t u h
  cases t with
  | base t =>
    cases u with
    | base u => exact congrArg _ (SineTerm.code_injective h)
    | extra i => exact (extra_ne _ _ h).elim
  | extra i =>
    cases u with
    | base u => exact (extra_ne _ _ h.symm).elim
    | extra j =>
      simp only [code,Nat.pair_eq_pair,add_right_inj,Fin.val_inj] at h
      exact congrArg _ h.2.2.2

end Plane.Pad.Term
