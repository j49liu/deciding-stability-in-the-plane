import Plane.ScoreBasin

/-!
# Uniform distance gaps in one basin

The reductions below use only the fixed heights and an explicit
horizontal mesh of step 1/8000. An accuracy of 1/4000 suffices at
each query point.
-/
noncomputable section
namespace Plane.Escape
open Real Set Metric Scalar Heights

private theorem point_continuous (j : ℕ) : Continuous (point j) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_const

theorem point_distance (j : ℕ) (x y : ℝ) : dist (point j x) (point j y) ≤ |x-y| := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i
  fin_cases i <;> simp [point,Real.norm_eq_abs]

theorem boundary_segment {A : Set Pt} {j : ℕ}
    (h₀ : point j 0 ∈ A) (h₁ : point j 24 ∉ A) :
    ∃ x ∈ Icc (0:ℝ) 24, point j x ∈ frontier A := by
  let S := point j '' Icc (0:ℝ) 24
  have hp : IsPreconnected S := isPreconnected_Icc.image (point j)
    (point_continuous j).continuousOn
  have hs : S ⊆ closure A ∪ closure Aᶜ := by
    intro z _
    by_cases h : z ∈ A
    · exact Or.inl (subset_closure h)
    · exact Or.inr (subset_closure (show z ∈ Aᶜ from h))
  obtain ⟨z,⟨x,hx,rfl⟩,hz⟩ := isPreconnected_closed_iff.mp hp _ _
    isClosed_closure isClosed_closure hs
    ⟨point j 0, ⟨0,by norm_num,rfl⟩,subset_closure h₀⟩
    ⟨point j 24,⟨24,by norm_num,rfl⟩,subset_closure (show point j 24 ∈ Aᶜ from h₁)⟩
  exact ⟨x,hx,by rwa [frontier_eq_closure_inter_closure]⟩

/-- Some input never halts, so the fixed basin has a nonempty complement. -/
private theorem missing : ∃ j, ¬ Machine.Predicate j := by
  by_contra! h
  have he : Machine.Predicate = fun _ => True := funext fun j => propext (iff_true_intro (h j))
  apply Machine.predicate_not_computable
  rw [he]
  exact ⟨fun _ => isTrue trivial,Computable.const true⟩

def basin (H : Formula) (M e : ℕ) := {z | ODE.Basin (field M H e) z}

namespace Fixed
variable {H : Formula} {M e : ℕ} (a : Fixed H M e)

include a

theorem boundary_hit {j : ℕ} (hj : ¬ Machine.Predicate j) :
    ∃ x ∈ Icc (0:ℝ) 24, point j x ∈ frontier (basin H M e) :=
  boundary_segment (a.strip e _ (by simp [point])) (fun h => hj ((a.basin_iff j).mp h))

theorem nonempty :
    (basin H M e).Nonempty ∧ (basin H M e)ᶜ.Nonempty ∧
      (frontier (basin H M e)).Nonempty := by
  obtain ⟨j,hj⟩ := missing
  obtain ⟨x,_,hx⟩ := a.boundary_hit hj
  exact ⟨⟨0,a.strip e 0 (by simp)⟩,
    ⟨point j 24,fun h => hj ((a.basin_iff j).mp h)⟩,⟨_,hx⟩⟩

theorem gap (j : ℕ) :
    (Machine.Predicate j →
      infDist (point j 24) (basin H M e) = 0 ∧
      1/1000 ≤ infDist (point j 24) (basin H M e)ᶜ) ∧
    (¬ Machine.Predicate j →
      1/1000 ≤ infDist (point j 24) (basin H M e) ∧
      infDist (point j 24) (basin H M e)ᶜ = 0) := by
  constructor
  · intro hj
    refine ⟨infDist_zero_of_mem ((a.basin_iff j).mpr hj),
      (le_infDist a.nonempty.2.1).mpr (fun z hz => ?_)⟩
    exact le_of_not_gt (fun ht => hz ((a.basin_disk (j := j) (z := z) (by rw [dist_comm]; exact ht.le)).mpr hj))
  · intro hj
    refine ⟨(le_infDist a.nonempty.1).mpr (fun z hz => ?_),
      infDist_zero_of_mem (fun h => hj ((a.basin_iff j).mp h))⟩
    exact le_of_not_gt (fun ht => hj ((a.basin_disk (j := j) (z := z) (by rw [dist_comm]; exact ht.le)).mp hz))

theorem frontier_gap {j : ℕ} (hj : Machine.Predicate j) (x : ℝ) :
    1/1000 ≤ infDist (point j x) (frontier (basin H M e)) := by
  apply (le_infDist a.nonempty.2.2).mpr
  intro z hz
  by_contra! hlt
  have ho : IsOpen (ball (point j x) (1/1000)) := isOpen_ball
  apply hz.2
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (ho.mem_nhds (show z ∈ _ from mem_ball.mpr (by rwa [dist_comm]))) ?_)
  intro u hu
  have he := (norm_le_pi_norm (u - point j x) 1).trans (show ‖u-point j x‖ ≤ 1/1000 by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hu).le)
  rw [Real.norm_eq_abs] at he
  exact a.basin_band hj he


theorem recover_basin {j : ℕ} {r : ℝ}
    (h : |r - infDist (point j 24) (basin H M e)| ≤ 1/4000) :
    Machine.Predicate j ↔ r < 1/2000 := by
  rw [abs_le] at h
  constructor
  · intro hj
    linarith [((a.gap j).1 hj).1]
  · intro hr
    by_contra hj
    linarith [((a.gap j).2 hj).1]

theorem recover_complement {j : ℕ} {r : ℝ}
    (h : |r - infDist (point j 24) (basin H M e)ᶜ| ≤ 1/4000) :
    Machine.Predicate j ↔ 1/2000 < r := by
  rw [abs_le] at h
  constructor
  · intro hj
    linarith [((a.gap j).1 hj).2]
  · intro hr
    by_contra hj
    linarith [((a.gap j).2 hj).2]

theorem recover_frontier {j : ℕ} (r : ℕ → ℝ)
    (h : ∀ i ≤ 192000, |r i - infDist (point j (i/8000)) (frontier (basin H M e))| ≤ 1/4000) :
    Machine.Predicate j ↔ ∀ i ≤ 192000, 1/2000 < r i := by
  constructor
  · intro hj i hi
    have he := abs_le.mp (h i hi)
    linarith [a.frontier_gap hj (i/8000)]
  · intro hr
    by_contra hj
    obtain ⟨x,hx,hf⟩ := a.boundary_hit hj
    let i := ⌊x*8000⌋₊
    have h₁ : (i : ℝ) ≤ x*8000 := Nat.floor_le (mul_nonneg hx.1 (by norm_num))
    have h₂ : x*8000 < (i : ℝ)+1 := Nat.lt_floor_add_one _
    have hi : i ≤ 192000 := by
      exact_mod_cast (show (i : ℝ) ≤ 192000 by linarith [hx.2])
    have hd : infDist (point j (i/8000)) (frontier (basin H M e)) ≤ 1/8000 :=
      (infDist_le_dist_of_mem hf).trans ((point_distance j _ _).trans
        (abs_le.mpr ⟨by linarith,by linarith⟩))
    linarith [hr i hi,(abs_le.mp (h i hi)).2]

end Fixed
end Plane.Escape
