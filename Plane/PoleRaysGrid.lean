import Plane.PoleRaysPoints

/-!
# A finite inner net of each rational disk

The square grid is four times finer than the requested precision.
Discard points outside the disk and include the origin. To approximate
a point away from the origin first move it inward by half the tolerance.
The grid error cannot take it outside the disk.
-/
noncomputable section
namespace Plane.Euler.Disk
open Scalar.Numeric

def count (a b d : ℕ) := Net.count a b (4*d)+1

def candidate (a b d j : ℕ) := Net.net a b (4*d) (j-1)

def retain (u : Scalar.Numeric.QCode) (i : ℕ) :=
  if ltQ (sqQ u) (lenQ i) then origin else i

theorem retain_pr : Primrec₂ retain :=
  (Primrec.ite (ltQ_pr.comp (sqQ_pr.comp .fst) (lenQ_pr.comp .snd)) (.const origin) .snd).to₂

def override (j i : ℕ) := if j = 0 then origin else i

theorem override_pr : Primrec₂ override :=
  (Primrec.ite (Primrec.eq.comp .fst (.const 0)) (.const origin) .snd).to₂

def net (a b d j : ℕ) :=
  override j (retain (Net.rat a b) (candidate a b d j))

theorem count_pr : Primrec (fun z : ℕ × ℕ × ℕ => count z.1 z.2.1 z.2.2) :=
  Primrec.succ.comp (Net.count_pr.comp (Primrec.fst.pair ((Primrec.fst.comp .snd).pair
    (Primrec.nat_mul.comp (.const 4) (Primrec.snd.comp .snd)))))

theorem candidate_pr : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => candidate z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have hj : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have hi : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => (z.1,z.2.1,4*z.2.2.1,z.2.2.2-1)) :=
    Primrec.fst.pair ((Primrec.fst.comp .snd).pair
      ((Primrec.nat_mul.comp (.const 4) (Primrec.fst.comp (Primrec.snd.comp .snd))).pair
        (Primrec.nat_sub.comp hj (.const 1))))
  simpa only [Function.comp_def,candidate] using Net.net_pr.comp hi

theorem net_pr : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => net z.1 z.2.1 z.2.2.1 z.2.2.2) :=
  override_pr.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
    (retain_pr.comp (Net.rat_pr.comp .fst (Primrec.fst.comp .snd)) candidate_pr)

theorem inside (a b d : ℕ) (_hb : 0 < b) (_hd : 0 < d) (j : ℕ) (_hj : j < count a b d) :
    ‖point (net a b d j)‖ ≤ (a:ℝ)/b := by
  have h : ‖point origin‖ ≤ (a:ℝ)/b := by rw [point_zero,norm_zero]; positivity
  unfold net override retain
  split
  · exact h
  split
  · exact h
  · rename_i hn
    rw [ltQ_iff,sqQ_val,Net.rat_val,lenQ_val,not_lt] at hn
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hn

private theorem step_inward {x : ℂ} {ε : ℝ} (hp : 0 < ε) (hx : ε < ‖x‖) :
    ∃ y : ℂ, ‖y‖ = ‖x‖ - ε ∧ ‖x-y‖ = ε := by
  let r := ε/‖x‖
  have hn := hp.trans hx
  have hr : r ≤ 1 := (div_le_one hn).mpr hx.le
  have he : r * ‖x‖ = ε := div_mul_cancel₀ _ hn.ne'
  refine ⟨(1-r) • x,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hr),sub_mul,one_mul,he]
  · rw [sub_smul,one_smul,sub_sub_cancel,norm_smul,
      Real.norm_of_nonneg (div_nonneg hp.le hn.le),he]

theorem cover (a b d : ℕ) (hb : 0 < b) (hd : 0 < d) (x : ℂ) (hx : ‖x‖ ≤ (a:ℝ)/b) :
    ∃ j < count a b d, ‖x - point (net a b d j)‖ ≤ (1:ℝ)/d := by
  let ε := (1:ℝ)/(2*d)
  have hp : 0 < ε := by unfold ε; positivity
  have hε : (1:ℝ)/d = ε+ε := by unfold ε; field_simp; ring
  rcases le_or_gt ‖x‖ ε with ht|ht
  · refine ⟨0,Nat.succ_pos _,?_⟩
    rw [net,override,ite_eq_left rfl,point_zero,sub_zero,hε]
    linarith
  obtain ⟨y,hy,hy'⟩ := step_inward hp ht
  obtain ⟨j,hj,he⟩ := Net.cover a b (4*d) hb (by positivity) (vec y)
    ((vec_le y).trans (by linarith))
  let i := Net.net a b (4*d) j
  have he' : ‖y - point i‖ ≤ ε :=
    (sub_le y i).trans ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by unfold ε; push_cast; field_simp; ring))
  have hbound : ‖point i‖ ≤ (a:ℝ)/b := by
    linarith [norm_le_norm_add_norm_sub y (point i)]
  have hgood : ¬ ltQ (sqQ (Net.rat a b)) (lenQ i) := by
    rw [ltQ_iff,sqQ_val,Net.rat_val,lenQ_val,not_lt]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hbound
  refine ⟨j+1,Nat.succ_lt_succ hj,?_⟩
  have hj' : net a b d (j+1) = i := by
    rw [net,override,ite_eq_right (Nat.succ_ne_zero _),show candidate a b d (j+1) = i by simp [candidate,i],
      retain,ite_eq_right hgood]
  rw [hj',hε]
  exact (norm_sub_le_norm_sub_add_norm_sub x y (point i)).trans (add_le_add hy'.le he')

theorem dense : DenseRange point := by
  apply Metric.denseRange_iff.mpr
  intro x ε hε
  obtain ⟨a,ha⟩ := exists_nat_gt ‖x‖
  obtain ⟨d,hd⟩ := exists_nat_one_div_lt hε
  obtain ⟨j,_,hj⟩ := cover a 1 (d+1) one_pos (Nat.succ_pos _) x (by simpa using ha.le)
  exact ⟨_,by rw [dist_eq_norm]; exact hj.trans_lt (by simpa using hd)⟩

def grid : Grid ℂ where
  pt := point
  dense := dense
  count := count
  net := net
  count_pr := count_pr
  net_pr := net_pr
  inside := inside
  cover := cover
  near := near.computablePred.to_re
  far := far.computablePred.to_re

end Plane.Euler.Disk
