import Plane.NetRoutines
import Plane.MeshRE
import Plane.MeshTrial

/-!
# Enumerating boxes in the domain of a partial flow

The time box is centered at L/d. We approximate the solution at the
left endpoint (L-1)/d, using zero when L = 0. A speed bound controls
the remaining time, at most 2/d.
-/

namespace Plane.Euler.Net
open Scalar.Numeric

def Probe (o : Oracle) (e i j : ℕ) (t : QCode) (w d : ℕ) : Prop :=
  ∃ R M H L : ℕ, o.bound e R M ∧ 0 < d ∧ 8*M ≤ d ∧ 8*B M H ≤ d ∧
    L ≤ H*d ∧ t = rat L d ∧ 0 < w ∧ w*(2*M + B M H) ≤ d ∧
    Trial grid (routines o) e R d (L-1) i j

theorem probe_re (o : Oracle) {α : Type} [Primcodable α] {e i j w d : α → ℕ} {t : α → QCode}
    (he : Primrec e) (hi : Primrec i) (hj : Primrec j) (ht : Primrec t)
    (hw : Primrec w) (hd : Primrec d) :
    REPred (fun a => Probe o (e a) (i a) (j a) (t a) (w a) (d a)) := by
  let P (a : α) (u : ℕ × ℕ × ℕ × ℕ) :=
    let (R,M,H,L) := u
    o.bound (e a) R M ∧ 0 < d a ∧ 8*M ≤ d a ∧ 8*B M H ≤ d a ∧
    L ≤ H*d a ∧ t a = rat L (d a) ∧ 0 < w a ∧ w a*(2*M + B M H) ≤ d a ∧
    Trial grid (routines o) (e a) R (d a) (L-1) (i a) (j a)
  apply (enum_exists (P := P) ?_).of_eq
  · intro a
    simp only [P,Probe,Prod.exists]
  have hx := Primrec.fst (α := α) (β := ℕ × ℕ × ℕ × ℕ)
  have hy := Primrec.snd (α := α) (β := ℕ × ℕ × ℕ × ℕ)
  have hR := Primrec.fst.comp hy
  have hM := Primrec.fst.comp (Primrec.snd.comp hy)
  have hH := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hy))
  have hL := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hy))
  have hB := B_primrec.comp hM hH
  have hd' := hd.comp hx
  have hw' := hw.comp hx
  refine both (Euler.pre o.bound_re ((he.comp hx).pair (hR.pair hM))) ?_
  refine both (Primrec.nat_lt.comp (.const 0) hd').computablePred.to_re ?_
  refine both (Primrec.nat_le.comp (Primrec.nat_mul.comp (.const 8) hM) hd').computablePred.to_re ?_
  refine both (Primrec.nat_le.comp (Primrec.nat_mul.comp (.const 8) hB) hd').computablePred.to_re ?_
  refine both (Primrec.nat_le.comp hL (Primrec.nat_mul.comp hH hd')).computablePred.to_re ?_
  refine both (Primrec.eq.comp (ht.comp hx) (rat_pr.comp hL hd')).computablePred.to_re ?_
  refine both (Primrec.nat_lt.comp (.const 0) hw').computablePred.to_re ?_
  refine both (Primrec.nat_le.comp (Primrec.nat_mul.comp hw'
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) hM) hB)) hd').computablePred.to_re ?_
  exact trial_re grid (routines o) (he.comp hx) hR hd'
    (Primrec.nat_sub.comp hL (.const 1)) (hi.comp hx) (hj.comp hx)

end Plane.Euler.Net
