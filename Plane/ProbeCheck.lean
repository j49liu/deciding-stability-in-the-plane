import Plane.ProbeObserve

/-! # Enumerating the strict conditions at the points of the unit square -/
namespace Plane.Probe.Window
open Euler.Net Scalar Numeric Plane.Cycle

variable {α : Type} [Primcodable α] {d : Region α}
    {f : α → Evolution ℂ} {F : α → ℂ → ℂ} {c : α → Tuple} {n : α → ℕ}

theorem line_known (hc : Primrec c) : LineKnown d (fun a _ => line (c a)) := by
  have hp := Primrec.fst.comp (Primrec.fst.comp hc)
  have hq := Primrec.snd.comp (Primrec.fst.comp hc)
  exact ⟨⟨Known.const (Primrec.fst.comp hp), Known.const (Primrec.snd.comp hp)⟩,
    ⟨Known.const (Primrec.fst.comp hq), Known.const (Primrec.snd.comp hq)⟩⟩

theorem shifted {v : α → Pt → ℝ} (hc : Primrec c) (hv : Known d v) :
    LineKnown d (fun i x => move (line (c i)) (v i x)) := by
  have h := line_known (d := d) hc
  exact ⟨h.1.add (hv.complex.mul h.2),h.2⟩

theorem unit_known (k : Fin 2) : Known d (fun _ x => (x k + 1)/2) := by
  refine (((Known.coord (D := d) k).add Known.one).mul
    (Known.num (invQ (natQ 2)))).eq ?_
  intro i x
  simp [div_eq_mul_inv]

theorem body_test (hs : System d f F) (hc : Primrec c) (hn : Primrec n)
    (hd : ∀ i x, d i x → Guard (c i) ∧ ‖x‖ ≤ 1) :
    Tested d (fun i x => Body (f i) (F i) (target (n i)) (c i) x) := by
  have ha : Known d (fun i _ => a (c i)) := Known.const (Primrec.fst.comp (Primrec.snd.comp hc))
  have hv := Primrec.snd.comp (Primrec.snd.comp hc)
  have hb : Known d (fun i _ => b (c i)) := Known.const (Primrec.fst.comp hv)
  have hp : Known d (fun i _ => p (c i)) :=
    Known.const (Primrec.fst.comp (Primrec.snd.comp hv))
  have hq : Known d (fun i _ => q (c i)) :=
    Known.const (Primrec.snd.comp (Primrec.snd.comp hv))
  have hr : Known d (fun i x => r (c i) x) := ((unit_known 0).mul (hq.sub hp)).add hp
  have ht : Known d (fun i x => t (c i) x) := ha.add ((unit_known 1).mul (hb.sub ha))
  have hu : Known d (fun i x => s (c i) x) := (unit_known 1).mul hb
  have hs' (i x) (hx : d i x) := (s_mem (hd i x hx).1 (hd i x hx).2).1
  have ht' (i x) (hx : d i x) := (hd i x hx).1.1.le.trans (t_mem (hd i x hx).1 (hd i x hx).2).1
  have hl := shifted hc hr
  have h₁ := (four_tests hs hl ha (fun _ _ h => (hd _ _ h).1.1.le)).1
  have h₂ := (four_tests hs hl hb (fun _ _ h =>
    (hd _ _ h).1.1.le.trans (hd _ _ h).1.2.le)).2.1
  have h₃ := (four_tests hs (shifted hc hp) ht ht').2.2.1
  have h₄ := (four_tests hs (shifted hc hq) ht ht').2.2.2
  exact hl.1.ne.and (hl.2.ne.and ((along_test hs hl hu hs' hn).and
    (h₁.and (h₂.and ((normal_test hs hl ht ht').and (h₃.and h₄))))))

theorem check_test {D : α → Prop} (hs : System (UnitDomain D) f F) (hc : Primrec c)
    (hn : Primrec n) :
    Tested (UnitDomain D) (fun i x => Check (f i) (F i) (target (n i)) (c i) x) := by
  have hg : Tested (UnitDomain D) (fun i _ => Guard (c i)) :=
    Tested.const (guard_pr.comp hc).computablePred.to_re
  refine hg.guard (body_test (hs.weaken ?_) hc hn ?_)
  · exact fun _ _ h => h.1
  exact fun _ _ h => ⟨h.2,h.1.2⟩

end Plane.Probe.Window
