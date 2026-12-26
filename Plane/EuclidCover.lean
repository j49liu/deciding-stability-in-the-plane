import Plane.DistanceResult
import Plane.PoleRaysPoints
import Plane.ProbeEither
import Plane.ProbeCoords

/-! # Semideciding containment of translated Euclidean disks

A mesh of the enclosing square suffices. Keep the grid points whose
distance from the center is at most the radius plus twice the mesh.
The small closed squares about the retained points cover the disk.
Conversely, their Euclidean overshoot tends uniformly to zero.
-/

noncomputable section
namespace Plane.Distance.Euclid
open Euler Euler.Net Metric Set
open Escape (coords)

variable {S : Set Pt}

theorem closed_iff {A : Set ℂ} (ho : IsOpen A) (hc : Aᶜ.Nonempty) (x : ℂ) (r : ℝ) :
    closedBall x r ⊆ A ↔ r < infDist x Aᶜ := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := exists_mem_closure_infDist_eq_dist hc x
    rw [ho.isClosed_compl.closure_eq] at hy
    exact lt_of_not_ge fun hb => hy (h (mem_closedBall'.mpr (he.ge.trans hb)))
  · intro h y hy
    exact ball_infDist_compl_subset (closedBall_subset_ball h hy)

theorem pull_nonempty (h : S.Nonempty) : (coords ⁻¹' S).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact ⟨coords.symm x,by simpa⟩

def Cover (S : Set Pt) (i a b n : ℕ) :=
  ∀ j < count a b (n+1),
    (a:ℝ)/b + (2:ℝ)/(n+1) < ‖Disk.point (net a b (n+1) j)‖ ∨
      closedBall (pt (update 1 i (net a b (n+1) j))) ((1:ℝ)/(n+1)) ⊆ S

private theorem translated (i l : ℕ) :
    coords.symm (pt (update 1 i l)) = coords.symm (pt i) + Disk.point l := by
  simp only [update_pt,Nat.cast_one,div_one,one_smul,map_add]
  rfl

theorem cover_iff (ho : IsOpen S) (hc : Sᶜ.Nonempty) (i a b : ℕ) (hb : 0 < b) :
    (∃ n, Cover S i a b n) ↔ closedBall (coords.symm (pt i)) ((a:ℝ)/b) ⊆ coords ⁻¹' S := by
  constructor
  · rintro ⟨n,hn⟩ x hx
    rw [mem_closedBall,dist_eq_norm] at hx
    have hs := (norm_coords _).trans hx
    rw [map_sub,coords.apply_symm_apply] at hs
    obtain ⟨j,hj,hxj⟩ := cover a b (n+1) hb (Nat.succ_pos _) _ hs
    let l := net a b (n+1) j
    have hnear : coords x ∈ closedBall (pt (update 1 i l)) ((1:ℝ)/(n+1)) := by
      rw [mem_closedBall,dist_eq_norm,update_pt,Nat.cast_one,div_one,one_smul,← sub_sub]
      simpa using hxj
    rcases hn j hj with h|h
    · have he := norm_uncoords (coords x - pt (update 1 i l))
      rw [map_sub,coords.symm_apply_apply,translated,← sub_sub] at he
      rw [mem_closedBall,dist_eq_norm] at hnear
      have ht := norm_le_norm_add_norm_sub (x - coords.symm (pt i)) (Disk.point l)
      change (a:ℝ)/b + (2:ℝ)/(n+1) < ‖Disk.point l‖ at h
      rw [show (2:ℝ)/(n+1) = 2 * (1/(n+1)) by ring] at h
      linarith only [ht,he,hnear,hx,h]
    exact h hnear
  intro h
  have hr := (closed_iff (ho.preimage coords.continuous) (pull_nonempty hc) _ _).mp h
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hr) (by norm_num : (0:ℝ) < 4))
  refine ⟨n,fun j _ => ?_⟩
  let l := net a b (n+1) j
  apply or_iff_not_imp_left.mpr
  intro ht z hz
  have h₀ : ‖Disk.point l‖ ≤ (a:ℝ)/b + (2:ℝ)/(n+1) := not_lt.mp ht
  have he := norm_uncoords (z - pt (update 1 i l))
  rw [map_sub,translated,← sub_sub] at he
  rw [mem_closedBall,dist_eq_norm] at hz
  change ‖z - pt (update 1 i l)‖ ≤ (1:ℝ)/(n+1) at hz
  have hu : dist (coords.symm z) (coords.symm (pt i)) <
      infDist (coords.symm (pt i)) (coords ⁻¹' S)ᶜ := by
    rw [dist_eq_norm]
    have hk := norm_le_norm_add_norm_sub (Disk.point l) (coords.symm z - coords.symm (pt i))
    rw [norm_sub_rev (Disk.point l)] at hk
    rw [show (2:ℝ)/(n+1) = 2 * (1/(n+1)) by ring] at h₀
    linarith only [he,hz,h₀,hn,hk]
  have hw : coords.symm z ∈ coords ⁻¹' S := ball_infDist_compl_subset (mem_ball.mpr hu)
  simpa using hw

theorem cover_re
    (h : REPred (fun z : Distance.Test => closedBall (pt z.1) ((z.2.1:ℝ)/(z.2.2+1)) ⊆ S)) :
    REPred (fun z : Distance.Test × ℕ => Cover S z.1.1 z.1.2.1 (z.1.2.2+1) z.2) := by
  have hi := Primrec.fst.comp (Primrec.fst (α := Distance.Test) (β := ℕ))
  have ht := Primrec.snd.comp (Primrec.fst (α := Distance.Test) (β := ℕ))
  have ha := Primrec.fst.comp ht
  have hb := Primrec.succ.comp (Primrec.snd.comp ht)
  have hn := Primrec.succ.comp (Primrec.snd (α := Distance.Test) (β := ℕ))
  unfold Cover
  apply enum_all (count_pr.comp (ha.pair (hb.pair hn)))
  have hp := Primrec.fst (α := Distance.Test × ℕ) (β := ℕ)
  have hl := net_pr.comp ((ha.comp hp).pair ((hb.comp hp).pair ((hn.comp hp).pair .snd)))
  have hu := update_pr.comp ((Primrec.const 1).pair ((hi.comp hp).pair hl))
  have hh := Disk.far.comp (hl.pair ((ha.comp hp).pair
    ((hb.comp hp).pair ((Primrec.const 2).pair (hn.comp hp)))))
  have hk := Euler.pre h (hu.pair ((Primrec.const 1).pair (Primrec.snd.comp hp)))
  apply (either hh.computablePred.to_re hk).of_eq
  intro z
  norm_num only [Nat.cast_succ,Nat.cast_zero]

theorem translated_re (ho : IsOpen S) (hc : Sᶜ.Nonempty)
    (h : REPred (fun z : Distance.Test => closedBall (pt z.1) ((z.2.1:ℝ)/(z.2.2+1)) ⊆ S)) :
    REPred (fun z : Distance.Test =>
      closedBall (coords.symm (pt z.1)) ((z.2.1:ℝ)/(z.2.2+1)) ⊆ coords ⁻¹' S) := by
  apply (Index.project_enumerable (P := fun (z : Distance.Test) n => Cover S z.1 z.2.1 (z.2.2+1) n)
    (cover_re h)).of_eq
  intro z
  simpa only [Nat.cast_succ] using! cover_iff ho hc z.1 z.2.1 _ (Nat.succ_pos z.2.2)

end Plane.Distance.Euclid
