import Plane.ProbeSystem

/-! # Computing the reversed vector field from the same input name -/

namespace Plane.Euler.Net
open Scalar Numeric

private def negatePoint (i : ℕ) :=
  Encodable.encode (negQ (unpack i).1,negQ (unpack i).2)

private theorem negatePoint_pr : Primrec negatePoint :=
  Primrec.encode.comp ((negQ_pr.comp (Primrec.fst.comp unpack_pr)).pair
    (negQ_pr.comp (Primrec.snd.comp unpack_pr)))

private theorem negatePoint_pt (i : ℕ) : pt (negatePoint i) = -(pt i) := by
  funext k
  fin_cases k <;> simp only [Fin.zero_eta,Fin.mk_one,pt_zero,pt_one,Pi.neg_apply,negatePoint,
    unpack_encode,neg_val]

def Oracle.neg (o : Oracle) : Oracle where
  bound := o.bound
  bound_re := o.bound_re
  value e d i j := ∃ k, o.value e d i k ∧ negatePoint k = j
  value_re := by
    apply Index.project_enumerable (P := fun (z : ℕ × ℕ × ℕ × ℕ) k =>
      o.value z.1 z.2.1 z.2.2.1 k ∧ negatePoint k = z.2.2.2)
    have hx := Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ)
    have hy := Primrec.snd.comp hx
    have hz := Primrec.snd.comp hy
    have h := (Primrec.fst.comp hx).pair
      ((Primrec.fst.comp hy).pair ((Primrec.fst.comp hz).pair .snd))
    have h₁ := Euler.pre (P := fun z : ℕ × ℕ × ℕ × ℕ => o.value z.1 z.2.1 z.2.2.1 z.2.2.2)
      o.value_re h
    refine both h₁ ?_
    exact (Primrec.eq.comp (negatePoint_pr.comp .snd)
      (Primrec.snd.comp hz)).computablePred.to_re

theorem Accurate.neg {o : Oracle} {e : ℕ} {F : Pt → Pt} (h : Accurate o e F) :
    Accurate o.neg e (-F) := by
  refine ⟨h.get,fun R M hb => ?_,fun d hd i => ?_,?_⟩
  · have hr := h.bounds R M hb
    constructor
    · intro x hx
      simpa using hr.speed x hx
    intro x y hx hy
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,norm_sub_rev]
    exact hr.lip x y hx hy
  · obtain ⟨k,hk⟩ := h.next d hd i
    exact ⟨_,k,hk,rfl⟩
  · rintro d hd i j ⟨k,hk,rfl⟩
    rw [negatePoint_pt,Pi.neg_apply,neg_sub_neg,norm_sub_rev]
    exact h.approx d hd i k hk

end Plane.Euler.Net

namespace Plane.Probe
open Euler.Net

theorem System.reverse {α : Type} [Primcodable α] {D : Region α} {f b : α → Evolution ℂ} {F : α → ℂ → ℂ}
    (h : System D f F) (hb : ∀ a x, D a x → (b a).Solves (-F a)) :
    System D b (fun a => -F a) := by
  obtain ⟨o,e,he,h⟩ := h
  refine ⟨o.neg,e,he,fun a x hx => ⟨?_,hb a x hx⟩⟩
  rw [pointField_neg]
  exact (h a x hx).1.neg

end Plane.Probe
