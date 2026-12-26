import Plane.SmoothData

/-! # Evaluating the field at rational points by strict cell membership -/
noncomputable section
namespace Plane.Approx.Data
open Euler Euler.Net Scalar.Numeric

variable {α : Type} [Primcodable α] {e d i l m : α → ℕ} {v : α → QCode}

theorem close_re (hi : Primrec i) (hl : Primrec l) (hm : Primrec m) :
    REPred (fun a => ‖pt (i a) - pt (l a)‖ < (2:ℝ)/m a) := by
  have h₀ := unpack_pr.comp hi
  have h₁ := unpack_pr.comp hl
  have hk := normQ_pr.comp ((subQ_pr.comp (Primrec.fst.comp h₀) (Primrec.fst.comp h₁)).pair
    (subQ_pr.comp (Primrec.snd.comp h₀) (Primrec.snd.comp h₁)))
  refine ((ltQ_pr.comp hk (rat_pr.comp (.const 2) hm)).of_eq ?_).computablePred.to_re
  intro a
  rw [ltQ_iff,rat_val,norm_point,normQ]
  simp only [Pi.sub_apply,pt_zero,pt_one,Nat.cast_ofNat]
  split
  · rename_i h
    rw [ltQ_iff,abs_val,abs_val,sub_val,sub_val] at h
    rw [abs_val,sub_val,max_eq_right h.le]
  · rename_i h
    rw [ltQ_iff,abs_val,abs_val,sub_val,sub_val,not_lt] at h
    rw [abs_val,sub_val,max_eq_left h]

def sample (s : Source) (e d i : ℕ) (v : QCode) :=
  ∃ r : ℕ, ‖pt i‖ < r ∧ ∃ t : Answer, s.read (e,r,[],d) t ∧
    ∃ j < t.2.length, ‖pt i - pt (net r 1 t.1 j)‖ < (2:ℝ)/t.1 ∧ v = t.2.getD j (natQ 0)

theorem sample_re (s : Source) (he : Primrec e) (hd : Primrec d)
    (hi : Primrec i) (hv : Primrec v) :
    REPred (fun a => sample s (e a) (d a) (i a) (v a)) := by
  unfold sample
  apply enum_exists
  apply both
  · refine ((ltQ_pr.comp (normQ_pr.comp (unpack_pr.comp (hi.comp .fst)))
      (natQ_pr.comp .snd)).of_eq ?_).computablePred.to_re
    intro a
    simp [ltQ_iff]
  apply enum_exists
  have ha := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := Answer))
  have hr := Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := Answer))
  have hm := Primrec.fst.comp (Primrec.snd (α := α × ℕ) (β := Answer))
  have ht := Primrec.snd.comp (Primrec.snd (α := α × ℕ) (β := Answer))
  apply both (Euler.pre s.re (((he.comp ha).pair
    (hr.pair ((Primrec.const []).pair (hd.comp ha)))).pair .snd))
  apply enum_exists
  apply both (Primrec.nat_lt.comp .snd
    (Primrec.list_length.comp (ht.comp .fst))).computablePred.to_re
  apply both (close_re ((hi.comp ha).comp .fst)
    (net_pr.comp ((hr.comp .fst).pair ((Primrec.const 1).pair ((hm.comp .fst).pair .snd))))
    (hm.comp .fst))
  exact (Primrec.eq.comp ((hv.comp ha).comp .fst)
    ((Primrec.list_getD (natQ 0)).comp (ht.comp .fst) .snd)).computablePred.to_re

def point (s : Fin 2 → Source) (e d i j : ℕ) :=
  ∃ u : Code, j = Encodable.encode u ∧ sample (s 0) e d i u.1 ∧ sample (s 1) e d i u.2

theorem point_re (s : Fin 2 → Source) :
    REPred (fun p : ℕ × ℕ × ℕ × ℕ => point s p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold point
  apply enum_exists
  have hp := Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := Code)
  have he := Primrec.fst.comp hp
  have hd := Primrec.fst.comp (Primrec.snd.comp hp)
  have ht := Primrec.snd.comp (Primrec.snd.comp hp)
  have hi := Primrec.fst.comp ht
  exact both (Primrec.eq.comp (Primrec.snd.comp ht) (Primrec.encode.comp .snd)).computablePred.to_re
    (both (sample_re _ he hd hi (Primrec.fst.comp .snd))
      (sample_re _ he hd hi (Primrec.snd.comp .snd)))

variable {s : Source} {k n : ℕ} {f : Pt → ℝ}
theorem Good.sample_at (h : Good s k f) (hn : 0 < n) (i : ℕ) :
    (∃ v, sample s k n i v) ∧ ∀ v, sample s k n i v →
      |val v - f (pt i)| ≤ (1:ℝ)/n := by
  constructor
  · obtain ⟨r,hr⟩ := exists_nat_gt ‖pt i‖
    obtain ⟨t,ht⟩ := h.get r [] n hn
    obtain ⟨j,hj,hu⟩ := ((h.accept r [] n hn t ht).2.2 (pt i) hr.le).1
    exact ⟨_,r,hr,t,ht,j,hj,hu,rfl⟩
  rintro _ ⟨r,hr,t,ht,j,hj,hu,rfl⟩
  rw [List.getD_eq_getElem _ _ hj]
  exact ((h.accept r [] n hn t ht).2.2 (pt i) hr.le).2 j hj hu.le

end Plane.Approx.Data
