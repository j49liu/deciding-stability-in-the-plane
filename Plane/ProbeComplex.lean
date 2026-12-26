import Plane.ProbeQuery

namespace Plane.Probe
open Euler Euler.Net Scalar Numeric
open Escape (coords)
open scoped ComplexConjugate

variable {α : Type} [Primcodable α] {D : Region α}
  {f : α → Evolution ℂ} {F : α → ℂ → ℂ} {z y : α → Pt → ℂ}
  {r : α → Pt → ℝ}

theorem System.value (s : System D f F) (hz : K D z) :
    K D (fun a x => F a (z a x)) := by
  obtain ⟨o,e,he,h⟩ := s
  let R (a : α) (p : ℕ × ℕ × ℕ × ℕ) (x : Pt) :=
    FieldProbe o (e a) p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
    ‖coords (z a x) - pt p.1‖ < 1/(p.2.2.2:ℝ)
  have hR : Tested (fun b : α × ℕ × ℕ × ℕ × ℕ => D b.1) (fun b x => R b.1 b.2 x) := by
    have hy := Primrec.snd (α := α) (β := ℕ × ℕ × ℕ × ℕ)
    have hi := Primrec.fst.comp hy
    have hj := Primrec.fst.comp (Primrec.snd.comp hy)
    have hu := Primrec.snd.comp (Primrec.snd.comp hy)
    have hd := Primrec.snd.comp hu
    exact (Tested.const (fieldProbe_re o (he.comp .fst) hi hj (Primrec.fst.comp hu) hd)).and
      (hz.input .fst hi hd)
  refine K.result (R := R) hR (Primrec.fst.comp .snd)
    (Primrec.fst.comp (Primrec.snd.comp .snd)) ?_ ?_
  · intro a x hx p hp
    simpa only [pointField_coords] using fieldProbe_sound (h a x hx).1 hp.1 hp.2.le
  intro a x hx n hn
  obtain ⟨i,j,d,_,hp,hi⟩ := fieldProbe_complete (h a x hx).1 hn (coords (z a x))
  exact ⟨(i,j,n,d),⟨hp,hi⟩,rfl⟩

theorem K.add (hz : K D z) (hy : K D y) : K D (fun a x => z a x + y a x) :=
  ⟨hz.1.add hy.1,hz.2.add hy.2⟩

theorem K.sub (hz : K D z) (hy : K D y) : K D (fun a x => z a x - y a x) :=
  ⟨hz.1.sub hy.1,hz.2.sub hy.2⟩

theorem K.mul (hz : K D z) (hy : K D y) : K D (fun a x => z a x * y a x) :=
  ⟨(hz.1.mul hy.1).sub (hz.2.mul hy.2),(hz.1.mul hy.2).add (hz.2.mul hy.1)⟩

theorem K.conj (hz : K D z) : K D (fun a x => conj (z a x)) :=
  ⟨hz.1,hz.2.neg⟩

theorem Known.complex (hr : Known D r) : K D (fun a x => ↑(r a x)) := ⟨hr,Known.zero⟩

theorem K.ne (hz : K D z) : Tested D (fun a x => z a x ≠ 0) :=
  hz.normSq.pos.iff (fun _ _ _ => by rw [sq_pos_iff]; simp)

end Plane.Probe
