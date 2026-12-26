import Plane.CubePoints

/-! # Rational grids of the closed sup-norm cubes

One integer in base 2ad+1 enumerates a tuple of coordinate indices.
Each coordinate uses the planar grid's rational placement rule.
-/

noncomputable section
namespace Plane.Euler.Cube
open Scalar.Numeric

def digit (m j i : ℕ) := (j / m^i) % m

theorem digits {n m : ℕ} (hm : 0 < m) (u : Fin n → ℕ) (hu : ∀ i, u i < m) :
    ∃ j < m^n, ∀ i, digit m j i.val = u i := by
  induction n with
  | zero => exact ⟨0,by simp,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k,hk,h⟩ := ih (fun i => u i.succ) (fun i => hu i.succ)
    refine ⟨u 0 + m*k,?_,?_⟩
    · rw [pow_succ']
      have hx := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hk)
      rw [Nat.mul_succ] at hx
      have hh := hu 0
      omega
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hu 0)]
    change ((u 0 + m*k) / m^(l.val+1)) % m = u l.succ
    rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt (hu 0),zero_add]
    exact h l

def count (n a _b d : ℕ) := (2*(a*d)+1)^n

def net (n a b d j : ℕ) : ℕ :=
  encode (n := n) (fun k => Net.coord a b d (digit (2*(a*d)+1) j k.val))

theorem count_pr (n : ℕ) : Primrec (fun z : ℕ × ℕ × ℕ => count n z.1 z.2.1 z.2.2) :=
  Net.Series.pow_pr.comp (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
    (Primrec.nat_mul.comp .fst (Primrec.snd.comp .snd)))) (.const n)

theorem net_pr (n : ℕ) :
    Primrec (fun z : ℕ × ℕ × ℕ × ℕ => net n z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let Q := ℕ × ℕ × ℕ × ℕ
  have ha : Primrec (fun z : Q => z.1*z.2.2.1) :=
    Primrec.nat_mul.comp .fst (Primrec.fst.comp (Primrec.snd.comp .snd))
  have hb : Primrec (fun z : Q => z.2.1*z.2.2.1-1) :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.fst.comp .snd)
      (Primrec.fst.comp (Primrec.snd.comp .snd))) (.const 1)
  have hp := Primrec.fst (α := Q) (β := Fin n)
  have hm := Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) (ha.comp hp))
  have hj := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp))
  have hd := Primrec.nat_mod.comp (Primrec.nat_div.comp hj
    (Net.Series.pow_pr.comp hm (Primrec.fin_val.comp .snd))) hm
  exact (encode_pr n).comp (Primrec.fin_curry.mpr (hd.pair ((ha.comp hp).pair (hb.comp hp))).to₂)

@[simp] theorem net_val (n a b d j : ℕ) (k : Fin n) :
    pt n (net n a b d j) k =
      val (Net.coord a b d (digit (2*(a*d)+1) j k.val)) := by
  simp only [pt,net,unpack_encode]

theorem inside (n a b d : ℕ) (hb : 0 < b) (hd : 0 < d) (j : ℕ) (_ : j < count n a b d) :
    ‖pt n (net n a b d j)‖ ≤ (a:ℝ)/b := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  rw [net_val,Real.norm_eq_abs]
  exact Net.coord_inside hb hd (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))

theorem cover (n a b d : ℕ) (hb : 0 < b) (hd : 0 < d) (x : V n) (hx : ‖x‖ ≤ (a:ℝ)/b) :
    ∃ j < count n a b d, ‖x - pt n (net n a b d j)‖ ≤ (1:ℝ)/d := by
  choose u hu hv using fun i => Net.coord_cover hb hd
    (show |x i| ≤ (a:ℝ)/b from (norm_le_pi_norm x i).trans hx)
  obtain ⟨j,hj,h⟩ := digits (m := 2*(a*d)+1) (Nat.succ_pos _) u
    (fun i => Nat.lt_succ_of_le (hu i))
  refine ⟨j,hj,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  intro i
  rw [Pi.sub_apply,net_val,h,Real.norm_eq_abs]
  exact hv i

theorem dense (n : ℕ) : DenseRange (pt n) := by
  apply Metric.denseRange_iff.mpr
  intro x ε hε
  obtain ⟨a,ha⟩ := exists_nat_gt ‖x‖
  obtain ⟨d,hd⟩ := exists_nat_one_div_lt hε
  obtain ⟨j,_,hj⟩ := cover n a 1 (d+1) one_pos (Nat.succ_pos _) x (by simpa using ha.le)
  exact ⟨_,by rw [dist_eq_norm]; exact hj.trans_lt (by simpa using hd)⟩

def grid (n : ℕ) : Grid (V n) where
  pt := pt n
  dense := dense n
  count := count n
  net := net n
  count_pr := count_pr n
  net_pr := net_pr n
  inside := inside n
  cover := cover n
  near := (near_pr n).computablePred.to_re
  far := (far_pr n).computablePred.to_re

end Plane.Euler.Cube
