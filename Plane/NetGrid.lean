import Plane.NetPoints

/-!
# Finite nets inside the rational closed balls

The mesh in each coordinate runs from -a/b to a/b in increments
of 1/(bd). The pairing function enumerates the square of indices
from 0 through 2ad without a search.
-/

noncomputable section
namespace Plane.Euler.Net
open Scalar.Numeric

def count (a _b d : ℕ) := (2*(a*d)+1)^2

def coord (a b d i : ℕ) : QCode := (i,a*d,b*d-1)

def net (a b d j : ℕ) :=
  Encodable.encode (coord a b d j.unpair.1,coord a b d j.unpair.2)

theorem count_pr : Primrec (fun z : ℕ × ℕ × ℕ => count z.1 z.2.1 z.2.2) := by
  have h : Primrec (fun z : ℕ × ℕ × ℕ => 2*(z.1*z.2.2)+1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
      (Primrec.nat_mul.comp .fst (Primrec.snd.comp .snd)))
  simp only [count,sq]
  exact Primrec.nat_mul.comp h h

theorem net_pr : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => net z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have ha : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => z.1*z.2.2.1) :=
    Primrec.nat_mul.comp .fst (Primrec.fst.comp (Primrec.snd.comp .snd))
  have hb : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => z.2.1*z.2.2.1-1) :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.fst.comp .snd)
      (Primrec.fst.comp (Primrec.snd.comp .snd))) (.const 1)
  have hj : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  exact Primrec.encode.comp (((Primrec.fst.comp hj).pair (ha.pair hb)).pair
    ((Primrec.snd.comp hj).pair (ha.pair hb)))

variable {a b d i : ℕ}

theorem coord_val (hb : 0 < b) (hd : 0 < d) :
    val (coord a b d i) = ((i:ℝ) - a*d)/(b*d) := by
  simp only [val,coord,Nat.cast_pred (by positivity : 0 < b*d),sub_add_cancel,Nat.cast_mul]

theorem coord_inside (hb : 0 < b) (hd : 0 < d) (hi : i ≤ 2*(a*d)) :
    |val (coord a b d i)| ≤ (a:ℝ)/b := by
  have hi' : (i:ℝ) ≤ 2*(a*d) := by exact_mod_cast hi
  rw [coord_val hb hd,abs_div,abs_of_pos (by positivity : (0:ℝ) < b*d),
    div_le_iff₀ (by positivity),show (a:ℝ)/b*(b*d) = a*d by field_simp]
  exact abs_le.mpr ⟨by linarith [show 0 ≤ (i:ℝ) by positivity],by linarith⟩

theorem inside (a b d : ℕ) (hb : 0 < b) (hd : 0 < d) (j : ℕ) (hj : j < count a b d) :
    ‖pt (net a b d j)‖ ≤ (a:ℝ)/b := by
  have hm := Nat.max_sq_add_min_le_pair j.unpair.1 j.unpair.2
  rw [Nat.pair_unpair] at hm
  have ht : max j.unpair.1 j.unpair.2 ≤ 2*(a*d) := by
    apply Nat.le_of_lt_succ
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
      ((Nat.le_add_right _ _).trans hm |>.trans_lt hj)
  rw [norm_point,pt_zero,pt_one,net,unpack_encode]
  exact max_le (coord_inside hb hd (max_le_iff.mp ht).1)
    (coord_inside hb hd (max_le_iff.mp ht).2)

theorem coord_cover (hb : 0 < b) (hd : 0 < d) {x : ℝ} (hx : |x| ≤ (a:ℝ)/b) :
    ∃ i ≤ 2*(a*d), |x-val (coord a b d i)| ≤ (1:ℝ)/d := by
  have hp : (0:ℝ) < b := by positivity
  have hD : (0:ℝ) < d := by positivity
  have hx' := (le_div_iff₀ hp).mp hx
  rw [← abs_of_pos hp,← abs_mul,abs_le] at hx'
  let u := x*(b*d)+(a:ℝ)*d
  have hu : 0 ≤ u := by unfold u; nlinarith [mul_le_mul_of_nonneg_right hx'.1 hD.le]
  have hu' : u ≤ ((2*(a*d):ℕ):ℝ) := by
    unfold u
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hx'.2 hD.le]
  refine ⟨⌊u⌋₊,Nat.floor_le_of_le hu',?_⟩
  rw [coord_val hb hd,abs_le]
  have hl : ((⌊u⌋₊:ℕ):ℝ) ≤ x*(b*d)+(a:ℝ)*d := Nat.floor_le hu
  have ht : x*(b*d)+(a:ℝ)*d < ((⌊u⌋₊:ℕ):ℝ)+1 := Nat.lt_floor_add_one u
  have hm : (1:ℝ) ≤ b := by exact_mod_cast hb
  constructor
  · apply le_trans (neg_nonpos.mpr (by positivity : 0 ≤ (1:ℝ)/d))
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  · rw [sub_le_comm,le_div_iff₀ (by positivity),sub_mul,
      show (1:ℝ)/d*(b*d) = b by field_simp]
    linarith

theorem cover (a b d : ℕ) (hb : 0 < b) (hd : 0 < d) (x : Pt) (hx : ‖x‖ ≤ (a:ℝ)/b) :
    ∃ j < count a b d, ‖x - pt (net a b d j)‖ ≤ (1:ℝ)/d := by
  rw [norm_point,max_le_iff] at hx
  obtain ⟨i,hi,hx'⟩ := coord_cover hb hd hx.1
  obtain ⟨j,hj,hy'⟩ := coord_cover hb hd hx.2
  refine ⟨Nat.pair i j,(Nat.pair_lt_max_add_one_sq i j).trans_le ?_,?_⟩
  · unfold count
    exact Nat.pow_le_pow_left (Nat.succ_le_succ (max_le hi hj)) 2
  · simp only [norm_point,Pi.sub_apply,pt_zero,pt_one,net,unpack_encode,Nat.unpair_pair]
    exact max_le hx' hy'

theorem dense : DenseRange pt := by
  apply Metric.denseRange_iff.mpr
  intro x ε hε
  obtain ⟨a,ha⟩ := exists_nat_gt ‖x‖
  obtain ⟨d,hd⟩ := exists_nat_one_div_lt hε
  obtain ⟨j,_,hj⟩ := cover a 1 (d+1) one_pos (Nat.succ_pos _) x (by simpa using ha.le)
  exact ⟨_,by rw [dist_eq_norm]; exact hj.trans_lt (by simpa using hd)⟩

def grid : Grid Pt where
  pt := pt
  dense := dense
  count := count
  net := net
  count_pr := count_pr
  net_pr := net_pr
  inside := inside
  cover := cover
  near := near_pr.computablePred.to_re
  far := far_pr.computablePred.to_re

end Plane.Euler.Net
