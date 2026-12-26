import Plane.EuclidUpper

/-! # Euclidean gaps on the test disks and on the horizontal mesh -/

noncomputable section
namespace Plane.Distance.Euclid
open Metric Set Scalar Escape
open Euler.Net (norm_coords)

theorem gap_le {S : Set Pt} (hs : S.Nonempty) (x : Pt) :
    infDist x S ≤ distance (coords ⁻¹' S) x := by
  apply (le_infDist (pull_nonempty hs)).mpr
  intro y hy
  have h := norm_coords (coords.symm x - y)
  rw [map_sub,coords.apply_symm_apply,← dist_eq_norm,← dist_eq_norm] at h
  exact (infDist_le_dist_of_mem (show coords y ∈ S from hy)).trans h

theorem point_dist (j : ℕ) (x y : ℝ) :
    dist (coords.symm (point j x)) (coords.symm (point j y)) = |x-y| := by
  have he : coords.symm (point j x) - coords.symm (point j y) = ((x-y:ℝ):ℂ) := by
    apply Complex.ext <;> simp [point]
  rw [dist_eq_norm,he,Complex.norm_real,Real.norm_eq_abs]

variable {H : Formula} {M e : ℕ} (a : Fixed H M e)
include a

theorem disk {j : ℕ} {z : ℂ}
    (hz : z ∈ closedBall (coords.symm (point j 24)) (1/1000)) :
    z ∈ region H M e ↔ Machine.Predicate j := by
  have h := norm_coords (z - coords.symm (point j 24))
  rw [map_sub,coords.apply_symm_apply,← dist_eq_norm,← dist_eq_norm] at h
  exact a.basin_disk (h.trans (mem_closedBall.mp hz))

theorem gap (j : ℕ) :
    (Machine.Predicate j →
      distance (region H M e) (point j 24) = 0 ∧
      1/1000 ≤ distance (region H M e)ᶜ (point j 24)) ∧
    (¬ Machine.Predicate j →
      1/1000 ≤ distance (region H M e) (point j 24) ∧
      distance (region H M e)ᶜ (point j 24) = 0) := by
  have hx := disk a (j := j) (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1/1000))
  refine ⟨fun hj => ⟨infDist_zero_of_mem (hx.mpr hj),?_⟩,fun hj =>
    ⟨?_,infDist_zero_of_mem (show coords.symm (point j 24) ∈ (region H M e)ᶜ from mt hx.mp hj)⟩⟩
  · exact ((a.gap j).1 hj).2.trans (gap_le a.nonempty.2.1 _)
  exact ((a.gap j).2 hj).1.trans (gap_le a.nonempty.1 _)

theorem frontier_gap {j : ℕ} (hj : Machine.Predicate j) (x : ℝ) :
    1/1000 ≤ distance (frontier (region H M e)) (point j x) := by
  have he : coords ⁻¹' frontier (basin H M e) = frontier (region H M e) :=
    coords.toHomeomorph.preimage_frontier _
  rw [← he]
  exact (a.frontier_gap hj x).trans (gap_le a.nonempty.2.2 _)

theorem frontier_hit {j : ℕ} (hj : ¬ Machine.Predicate j) :
    ∃ i : ℕ, i ≤ 192000 ∧ distance (frontier (region H M e)) (point j (i/8000)) ≤ 1/8000 := by
  obtain ⟨x,hx,hf⟩ := a.boundary_hit hj
  have hh : coords.symm (point j x) ∈ frontier (region H M e) := by
    rw [show frontier (region H M e) = coords ⁻¹' frontier (basin H M e) from
      (coords.toHomeomorph.preimage_frontier _).symm]
    simpa
  let i := ⌊x*8000⌋₊
  have h₁ : (i : ℝ) ≤ x*8000 := Nat.floor_le (mul_nonneg hx.1 (by norm_num))
  have h₂ : x*8000 < (i : ℝ)+1 := Nat.lt_floor_add_one _
  have hi : i ≤ 192000 := by
    exact_mod_cast (show (i : ℝ) ≤ 192000 by linarith [hx.2])
  refine ⟨i,hi,(infDist_le_dist_of_mem hh).trans ?_⟩
  rw [point_dist,abs_le]
  constructor <;> linarith

end Plane.Distance.Euclid
