import Plane.EuclidCover

/-! # Euclidean distance cuts and computation at real arguments -/
noncomputable section
namespace Plane.Distance.Euclid
open Euler Euler.Net Metric Set Scalar Numeric Rates
open Escape (coords)

def distance (S : Set ℂ) (x : Pt) := infDist (coords.symm x) S

private theorem cmp_pr : PrimrecPred (fun z : Distance.Test × ℕ =>
    dist (coords.symm (pt z.1.1)) (coords.symm (pt z.2)) < (z.1.2.1:ℝ)/(z.1.2.2+1)) := by
  have hi : Primrec (fun z : Distance.Test × ℕ => unpack z.1.1) := unpack_pr.comp (Primrec.fst.comp .fst)
  have hj : Primrec (fun z : Distance.Test × ℕ => unpack z.2) := unpack_pr.comp .snd
  have ha := Disk.sqQ_pr.comp (subQ_pr.comp (Primrec.fst.comp hi) (Primrec.fst.comp hj))
  have hb := Disk.sqQ_pr.comp (subQ_pr.comp (Primrec.snd.comp hi) (Primrec.snd.comp hj))
  have h := Primrec.snd.comp (Primrec.fst (α := Distance.Test) (β := ℕ))
  have hc := rat_pr.comp (Primrec.fst.comp h) (Primrec.succ.comp (Primrec.snd.comp h))
  apply (ltQ_pr.comp (addQ_pr.comp ha hb) (Disk.sqQ_pr.comp hc)).of_eq
  intro z
  rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (by positivity),Complex.sq_norm,Complex.normSq_apply]
  simp [ltQ_iff,sq]

theorem open_cut {S : Set ℂ} (ho : IsOpen S) (hs : S.Nonempty)
    (hr : REPred (fun i => coords.symm (pt i) ∈ S)) :
    REPred (fun z : Distance.Test => distance S (pt z.1) < (z.2.1:ℝ)/(z.2.2+1)) := by
  have h := Euler.both (Euler.pre hr (Primrec.snd (α := Distance.Test))) cmp_pr.computablePred.to_re
  apply (Index.project_enumerable (P := fun z : Distance.Test => fun i =>
    coords.symm (pt i) ∈ S ∧ dist (coords.symm (pt z.1)) (coords.symm (pt i)) <
      (z.2.1:ℝ)/(z.2.2+1)) h).of_eq
  intro z
  rw [distance,infDist_lt_iff hs]
  constructor
  · rintro ⟨i,hi,hj⟩
    exact ⟨_,hi,hj⟩
  · rintro ⟨y,hy,hh⟩
    have hd := coords.symm.surjective.denseRange.comp dense coords.symm.continuous
    obtain ⟨i,hi,hb⟩ := hd.exists_mem_open
      (ho.inter (isOpen_ball (x := coords.symm (pt z.1)) (ε := (z.2.1:ℝ)/(z.2.2+1))))
      ⟨y,hy,mem_ball'.mpr hh⟩
    exact ⟨i,hi,mem_ball'.mp hb⟩

private theorem interior_frontier {S : Set ℂ} {x : ℂ} (hx : x ∈ S) (hc : Sᶜ.Nonempty) :
    infDist x (frontier S) = infDist x Sᶜ := by
  obtain ⟨y,hy,he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx (nonempty_compl.mp hc)
  refine le_antisymm ((infDist_le_dist_of_mem hy).trans_eq he.symm) ?_
  rw [← infDist_closure (s := Sᶜ)]
  exact infDist_le_infDist_of_subset (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
    ⟨y,hy⟩

theorem sum_dist {S : Set ℂ} (h : S.Nonempty) (hc : Sᶜ.Nonempty) (x : Pt) :
    distance (frontier S) x = distance S x + distance Sᶜ x := by
  unfold distance
  by_cases hx : coords.symm x ∈ S
  · rw [infDist_zero_of_mem hx,zero_add,interior_frontier hx hc]
  · have h' : coords.symm x ∈ Sᶜ := hx
    rw [infDist_zero_of_mem h',add_zero]
    simpa using interior_frontier h' (by simpa using h)

theorem extend {S : Set ℂ} (h : Approximates (distance S) 2) :
    ∃ n : ℕ × ℕ → ℕ, Algorithm halt (fun _ => n) ∧ ∀ (z : ℂ) (i p : ℕ),
      dist z (coords.symm (pt i)) ≤ 1/(p+1) →
      |(n (i,p):ℝ)/(p+1) - infDist z S| ≤ 3/(p+1) := by
  obtain ⟨n,hn,he⟩ := h
  refine ⟨n,hn,fun z i p hi => ?_⟩
  have h' := (lipschitz_infDist_pt S).dist_le_mul z (coords.symm (pt i))
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at h'
  have ha := abs_le.mp (h'.trans hi)
  have hb := abs_le.mp (he i p)
  norm_num [distance] at hb
  rw [show (3:ℝ)/(p+1) = 2/(p+1)+1/(p+1) by ring,abs_le]
  constructor <;> linarith

open Escape

def region (H : Formula) (M e : ℕ) := coords ⁻¹' basin H M e

variable {H : Formula} {M e : ℕ} (a : Fixed H M e)
include a

theorem disks :
    REPred (fun z : Distance.Test =>
      closedBall (coords.symm (pt z.1)) ((z.2.1:ℝ)/(z.2.2+1)) ⊆ region H M e) :=
  translated_re (reach a).1 a.nonempty.2.1 (reach a).2.2

theorem all_upper :
    Approximates (distance (region H M e)) 2 ∧
    Approximates (distance (region H M e)ᶜ) 2 ∧
    Approximates (distance (frontier (region H M e))) 2 := by
  have ho : IsOpen (region H M e) := (reach a).1.preimage coords.continuous
  have hs : (region H M e).Nonempty := pull_nonempty a.nonempty.1
  have hc : (region H M e)ᶜ.Nonempty := pull_nonempty a.nonempty.2.1
  have hp : REPred (fun i => coords.symm (pt i) ∈ region H M e) :=
    (reach a).2.1.of_eq fun _ => by simp [region]
  have h₁ := upper (f := distance (region H M e)) (fun _ => infDist_nonneg) (open_cut ho hs hp)
  have h₂ := lower (f := distance (region H M e)ᶜ) (fun _ => infDist_nonneg)
    ((disks a).of_eq fun _ => closed_iff ho hc _ _)
  refine ⟨two h₁,two h₂,?_⟩
  have he := funext (sum_dist hs hc)
  rw [he]
  exact add h₁ h₂

end Plane.Distance.Euclid
