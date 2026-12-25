import Plane.DistanceOracle

/-! # Rational cuts for distances to an open set, its complement and its boundary -/
namespace Plane.Distance
open Euler.Net Scalar.Numeric Metric Set
variable {S : Set Pt}

theorem interior_frontier {x : Pt} (hx : x ∈ S) (hc : Sᶜ.Nonempty) :
    infDist x (frontier S) = infDist x Sᶜ := by
  obtain ⟨y,hy,he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx (nonempty_compl.mp hc)
  refine le_antisymm ((infDist_le_dist_of_mem hy).trans_eq he.symm) ?_
  rw [← infDist_closure (s := Sᶜ)]
  exact infDist_le_infDist_of_subset (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
    ⟨y,hy⟩

theorem sum_dist (h : S.Nonempty) (hc : Sᶜ.Nonempty) (x : Pt) :
    infDist x (frontier S) = infDist x S + infDist x Sᶜ := by
  by_cases hx : x ∈ S
  · rw [infDist_zero_of_mem hx,zero_add,interior_frontier hx hc]
  · have h' : x ∈ Sᶜ := hx
    rw [infDist_zero_of_mem h',add_zero]
    simpa using interior_frontier h' (by simpa using h)

theorem closed_iff (ho : IsOpen S) (hc : Sᶜ.Nonempty) (x : Pt) (r : ℝ) :
    closedBall x r ⊆ S ↔ r < infDist x Sᶜ := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := exists_mem_closure_infDist_eq_dist hc x
    rw [ho.isClosed_compl.closure_eq] at hy
    exact lt_of_not_ge fun hb => hy (h (mem_closedBall'.mpr (he.ge.trans hb)))
  · intro h y hy
    exact ball_infDist_compl_subset (closedBall_subset_ball h hy)

theorem cmp_pr : PrimrecPred (fun z : Test × ℕ =>
    dist (pt z.1.1) (pt z.2) < (z.1.2.1:ℝ)/(z.1.2.2+1)) := by
  have hi : Primrec (fun z : Test × ℕ => unpack z.1.1) := unpack_pr.comp (Primrec.fst.comp .fst)
  have hj : Primrec (fun z : Test × ℕ => unpack z.2) := unpack_pr.comp .snd
  have ha := absQ_pr.comp (subQ_pr.comp (Primrec.fst.comp hi) (Primrec.fst.comp hj))
  have hb := absQ_pr.comp (subQ_pr.comp (Primrec.snd.comp hi) (Primrec.snd.comp hj))
  have h := Primrec.snd.comp (Primrec.fst (α := Test) (β := ℕ))
  have hc := rat_pr.comp (Primrec.fst.comp h) (Primrec.succ.comp (Primrec.snd.comp h))
  apply ((ltQ_pr.comp ha hc).and (ltQ_pr.comp hb hc)).of_eq
  intro z
  simp [dist_eq_norm,norm_point,ltQ_iff,max_lt_iff]

theorem open_cut (ho : IsOpen S) (hs : S.Nonempty)
    (hr : REPred (fun i => pt i ∈ S)) :
    REPred (fun z : Test => infDist (pt z.1) S < (z.2.1:ℝ)/(z.2.2+1)) := by
  have h := Euler.both (Euler.pre hr (Primrec.snd (α := Test))) cmp_pr.computablePred.to_re
  apply (Index.project_enumerable (P := fun z : Test => fun i =>
    pt i ∈ S ∧ dist (pt z.1) (pt i) < (z.2.1:ℝ)/(z.2.2+1)) h).of_eq
  intro z
  rw [infDist_lt_iff hs]
  constructor
  · rintro ⟨i,hi,hj⟩
    exact ⟨_,hi,hj⟩
  · rintro ⟨y,hy,hh⟩
    obtain ⟨i,hi,hb⟩ := dense.exists_mem_open
      (ho.inter (isOpen_ball (x := pt z.1) (ε := (z.2.1:ℝ)/(z.2.2+1))))
      ⟨y,hy,mem_ball'.mpr hh⟩
    exact ⟨i,hi,mem_ball'.mp hb⟩

end Plane.Distance
