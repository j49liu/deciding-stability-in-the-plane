import Plane.CubeData

/-! # Evaluating the field at rational points by strict cell membership -/
noncomputable section
namespace Plane.Euler.Cube.Data
open Scalar.Numeric

variable {n : ℕ}

variable {α : Type} [Primcodable α] {e d i l m : α → ℕ} {v : α → QCode}

theorem close_re (n : ℕ) (hi : Primrec i) (hl : Primrec l) (hm : Primrec m) :
    REPred (fun a => ‖pt n (i a) - pt n (l a)‖ < (2:ℝ)/m a) := by
  let u (a : α) (k : Fin n) := subQ (unpack n (i a) k) (unpack n (l a) k)
  have hu : Primrec u := Primrec.fin_curry.mpr
    (subQ_pr.comp (Primrec.fin_app.comp (((unpack_pr n).comp hi).comp .fst) .snd)
      (Primrec.fin_app.comp (((unpack_pr n).comp hl).comp .fst) .snd)).to₂
  refine ((norm_lt_pr hu (Net.rat_pr.comp (.const 2) hm)).of_eq ?_).computablePred.to_re
  intro a
  simp only [u,sub_val,Net.rat_val,Nat.cast_ofNat]
  rfl

def sample (s : Source n) (e d i : ℕ) (v : QCode) :=
  ∃ r : ℕ, ‖pt n i‖ < r ∧ ∃ t : Answer, s.read (e,r,[],d) t ∧
    ∃ j < t.2.length, ‖pt n i - pt n (net n r 1 t.1 j)‖ < (2:ℝ)/t.1 ∧ v = t.2.getD j (natQ 0)

theorem sample_re (s : Source n) (he : Primrec e) (hd : Primrec d)
    (hi : Primrec i) (hv : Primrec v) :
    REPred (fun a => sample s (e a) (d a) (i a) (v a)) := by
  unfold sample
  apply enum_exists
  apply both
  · refine ((norm_lt_pr ((unpack_pr n).comp (hi.comp .fst))
      (natQ_pr.comp .snd)).of_eq ?_).computablePred.to_re
    intro a
    simp only [nat_val]
    rfl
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
  apply both (close_re n ((hi.comp ha).comp .fst)
    ((net_pr n).comp ((hr.comp .fst).pair ((Primrec.const 1).pair ((hm.comp .fst).pair .snd))))
    (hm.comp .fst))
  exact (Primrec.eq.comp ((hv.comp ha).comp .fst)
    ((Primrec.list_getD (natQ 0)).comp (ht.comp .fst) .snd)).computablePred.to_re

def point (s : Fin n → Source n) (e d i j : ℕ) := ∀ k, sample (s k) e d i (unpack n j k)

theorem point_re (s : Fin n → Source n) :
    REPred (fun p : ℕ × ℕ × ℕ × ℕ => point s p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold point
  apply all_re
  intro k
  exact sample_re (s k) .fst (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd))
    (Primrec.fin_app.comp ((unpack_pr n).comp (Primrec.snd.comp (Primrec.snd.comp .snd))) (.const k))

variable {s : Source n} {k d : ℕ} {f : V n → ℝ}
theorem Good.sample_at (h : Good s k f) (hn : 0 < d) (i : ℕ) :
    (∃ v, sample s k d i v) ∧ ∀ v, sample s k d i v →
      |val v - f (pt n i)| ≤ (1:ℝ)/d := by
  constructor
  · obtain ⟨r,hr⟩ := exists_nat_gt ‖pt n i‖
    obtain ⟨t,ht⟩ := h.get r [] d hn
    obtain ⟨j,hj,hu⟩ := ((h.accept r [] d hn t ht).2.2 (pt n i) hr.le).1
    exact ⟨_,r,hr,t,ht,j,hj,hu,rfl⟩
  rintro _ ⟨r,hr,t,ht,j,hj,hu,rfl⟩
  rw [List.getD_eq_getElem _ _ hj]
  exact ((h.accept r [] d hn t ht).2.2 (pt n i) hr.le).2 j hj hu.le

end Plane.Euler.Cube.Data
