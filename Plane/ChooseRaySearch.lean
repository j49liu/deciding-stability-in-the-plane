import Plane.ChooseRayTaylor

/-! # Enumerating signed transverse radii -/

namespace Plane.ChooseRay
open Isolates Euler Focal Filter

variable {D : Exact} {g : Graph} {q : Tails}
variable {α : Type} [Primcodable α]

private theorem neg_known {u : α → ℝ} (hu : D.Known u) : D.Known (fun i => -u i) := by
  obtain ⟨j,hj⟩ := D.rat (-1)
  simpa [hj] using (Exact.Known.code D (Primrec.const j)).mul hu

private theorem lt_re {u v : α → ℝ} (hu : D.Known u) (hv : D.Known v) :
    REPred (fun i => u i < v i) := by
  obtain ⟨j,hj,hj'⟩ := hv.add (neg_known hu)
  apply (show REPred (fun i => 0 < D.val (j i)) from Partrec.comp D.pos_re hj).of_eq
  intro i
  simp only [hj',← sub_eq_add_neg,sub_pos]

private theorem zero_re (D : Exact) (hg : Isolates.Enumerable g) :
    REPred (fun y : ℕ × ℕ => ∃ b, g y.1 y.2 0 b ∧ D.val b.2 = 0) := by
  unfold Isolates.Enumerable at hg
  refine enum_exists (both ?_ ?_)
  · exact Euler.pre hg ((Primrec.fst.comp .fst).pair
      ((Primrec.snd.comp .fst).pair ((Primrec.const 0).pair .snd)))
  · exact (Exact.Known.code D (Primrec.snd.comp .snd)).eq_re (Exact.Known.zero D)

private theorem before_re (D : Exact) (hg : Isolates.Enumerable g) :
    REPred (fun y : ℕ × ℕ => ∀ i < y.2, ∃ b, g y.1 i 0 b ∧ D.val b.2 = 0) := by
  refine enum_all .snd ?_
  exact Euler.pre (P := fun y : ℕ × ℕ => ∃ b, g y.1 y.2 0 b ∧ D.val b.2 = 0)
    (zero_re D hg) ((Primrec.fst.comp .fst).pair .snd)

set_option maxHeartbeats 400000 in
/-- The last coordinate records the orientation. True means increasing
angle in the original coordinates. -/
theorem pass_re (D : Exact) (hg : Isolates.Enumerable g) (hq : Tails.Enumerable q) :
    REPred (fun y : ℕ × ℕ × Bool => Pass D.val g q y.1 y.2.1 y.2.2) := by
  let P (y : ℕ × ℕ × Bool) (w : ℕ × Coeff × ℕ × ℕ) :=
    q y.1 w.1 w.2.2.1 w.2.2.2 ∧ w.2.2.1 ≤ y.2.1 ∧ g y.1 w.1 0 w.2.1 ∧
      (∀ i < w.1, ∃ b, g y.1 i 0 b ∧ D.val b.2 = 0) ∧
      (w.2.2.2:ℝ) < ((y.2.1:ℝ)+1)*orient y.2.2 (D.val w.2.1.2)
  apply (enum_exists (P := P) ?_).of_eq
  · intro i; simp only [Pass,P,Prod.exists]
  have hi := Primrec.fst (α := ℕ × ℕ × Bool) (β := ℕ × Coeff × ℕ × ℕ)
  have hw := Primrec.snd (α := ℕ × ℕ × Bool) (β := ℕ × Coeff × ℕ × ℕ)
  have he := Primrec.fst.comp hi
  have hn := Primrec.fst.comp (Primrec.snd.comp hi)
  have hs := Primrec.snd.comp (Primrec.snd.comp hi)
  have hk := Primrec.fst.comp hw
  have ha := Primrec.fst.comp (Primrec.snd.comp hw)
  have hd := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hw))
  have hC := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hw))
  have hbefore := before_re D hg
  unfold Tails.Enumerable at hq
  unfold Isolates.Enumerable at hg
  have hT := Euler.pre hq (he.pair (hk.pair (hd.pair hC)))
  have hG := Euler.pre hg (he.pair (hk.pair ((Primrec.const 0).pair ha)))
  have hB := Euler.pre hbefore (he.pair hk)
  refine both hT ?_
  refine both (Primrec.nat_le.comp hd hn).computablePred.to_re ?_
  refine both hG ?_
  refine both hB ?_
  have hx := Exact.Known.code D (Primrec.snd.comp ha)
  exact lt_re (Exact.Known.nat D hC) (((Exact.Known.nat D hn).add (Exact.Known.one D)).mul
    (Exact.Known.ite (Primrec.eq.comp hs (.const true)) hx (neg_known hx)))

end Plane.ChooseRay
