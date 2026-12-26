import Plane.ProbeSystem

/-! # Composition of rational observations with a partial flow -/
namespace Plane.Probe
open Euler Euler.Net Scalar Numeric
open Escape (coords)
variable {α : Type} [Primcodable α] {D : Region α}
  {f : α → Evolution ℂ} {F : α → ℂ → ℂ} {z : α → Pt → ℂ} {t : α → Pt → ℝ}

abbrev Request := ℕ × ℕ × ℕ × ℕ × QCode

theorem System.run (s : System D f F) (hz : K D z) (ht : Known D t)
    (ht' : ∀ a x, D a x → 0 ≤ t a x) :
    Tested D (fun a x => (f a).live (z a x) (t a x)) ∧
      K (fun a x => D a x ∧ (f a).live (z a x) (t a x))
        (fun a x => (f a).run (z a x) (t a x)) := by
  obtain ⟨o,e,he,h⟩ := s
  let R (a : α) (p : Request) (x : Pt) :=
    Euler.Net.Probe o (e a) p.1 p.2.1 p.2.2.2.2 p.2.2.1 p.2.2.2.1 ∧
    ‖coords (z a x) - pt p.1‖ < 1/(p.2.2.2.1:ℝ) ∧
    |t a x - val p.2.2.2.2| < val (rat 1 p.2.2.2.1)
  have hR : Tested (fun b : α × Request => D b.1) (fun b x => R b.1 b.2 x) := by
    have hy := Primrec.snd (α := α) (β := Request)
    have hi := Primrec.fst.comp hy
    have hj := Primrec.fst.comp (Primrec.snd.comp hy)
    have hu := Primrec.snd.comp (Primrec.snd.comp hy)
    have hd := Primrec.fst.comp (Primrec.snd.comp hu)
    have hb := Primrec.snd.comp (Primrec.snd.comp hu)
    exact (Tested.const (probe_re o (he.comp .fst) hi hj hb (Primrec.fst.comp hu) hd)).and
      ((hz.input .fst hi hd).and (ht.ball .fst hb (rat_pr.comp (.const 1) hd)))
  have hs (a x) (hx : D a x) (p) (hp : R a p x) :
      (f a).live (z a x) (t a x) ∧
        ‖coords ((f a).run (z a x) (t a x)) - pt p.2.1‖ ≤ 1/(p.2.2.1:ℝ) := by
    have hh := probe_sound (point_traces (h a x hx).2) (h a x hx).1 hp.1
      hp.2.1.le (ht' a x hx) (by simpa using hp.2.2.le)
    simpa only [pointFlow_live,pointFlow_run] using hh
  have hc (a x) (hx : D a x ∧ (f a).live (z a x) (t a x)) (n : ℕ) (hn : 0 < n) :
      ∃ p, R a p x ∧ p.2.2.1 = n := by
    obtain ⟨i,j,b,d,_,hp,hi,hb⟩ := probe_complete (point_traces (h a x hx.1).2)
      (h a x hx.1).1 hn (ht' a x hx.1) ((pointFlow_live _ _ _).mpr hx.2)
    exact ⟨(i,j,n,d,b),⟨hp,hi,by simpa using hb⟩,rfl⟩
  refine ⟨(Tested.exists_ (D := D) (R := R) hR).iff (fun a x hx => ?_),
    K.result (R := R) (hR.weaken fun _ _ hh => hh.1)
      (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd))
      (fun a x hx p hp => (hs a x hx.1 p hp).2) hc⟩
  exact ⟨fun ⟨p,hp⟩ => (hs a x hx p hp).1,
    fun hl => (hc a x ⟨hx,hl⟩ 1 one_pos).imp fun _ => And.left⟩

end Plane.Probe
