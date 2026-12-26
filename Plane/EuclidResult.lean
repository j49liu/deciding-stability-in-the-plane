import Plane.EuclidLower

/-! # The fixed field in the Euclidean metric

The differential equation is still in real coordinates. We identify the
plane with ℂ for all radii, distances and neighborhoods. The parameter
l represents the positive integer height l+1.
-/

noncomputable section
namespace Plane.Distance.Euclid
open Escape Heights Scalar Rates Metric Filter Topology
open Euler.Net (norm_coords pt)

def Reaches (F : Pt → Pt) (z : Pt) :=
  ∃ γ, ODE.Solves F z γ ∧ ∃ t, 0 ≤ t ∧ ‖coords.symm (γ t)‖ < 1/4

/-- A distance name at rational points, recovery from every such name,
and a halting-oracle algorithm with an explicit error at real points. -/
def RealDegree (S : Set ℂ) :=
  Degree (distance S) ∧
    ∃ n : ℕ × ℕ → ℕ, Algorithm halt (fun _ => n) ∧ ∀ (z : ℂ) (i p : ℕ),
      dist z (coords.symm (pt i)) ≤ 1/(p+1) →
      |(n (i,p):ℝ)/(p+1) - infDist z S| ≤ 3/(p+1)

theorem real_degree {S : Set ℂ} (hu : Approximates (distance S) 2)
    (hl : ComputesHalting (distance S)) : RealDegree S :=
  ⟨degree hu hl,extend hu⟩

variable {H : Formula} {M e : ℕ} (a : Fixed H M e)
include a

theorem reaches_iff (z : Pt) : Reaches (field M H e) z ↔ ODE.Basin (field M H e) z := by
  constructor
  · rintro ⟨γ,hγ,t,ht,hx⟩
    apply (a.reaches_iff z).mp
    have h := norm_coords (coords.symm (γ t))
    rw [coords.apply_symm_apply] at h
    exact ⟨γ,hγ,t,ht,h.trans_lt hx⟩
  · rintro ⟨γ,hγ,ht⟩
    have hs : Tendsto (fun t => ‖coords.symm (γ t)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def,map_zero,norm_zero] using!
        ((coords.symm.continuous.tendsto _).comp ht).norm
    obtain ⟨t,h₀,h₁⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (hs.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
    exact ⟨γ,hγ,t,h₀,h₁⟩

theorem ray_complete :
    Index.Complete REPred (fun l => ODE.Basin (field M H e) (ray (l+1))) ∧
      Index.Complete REPred (fun l => Reaches (field M H e) (ray (l+1))) := by
  have hp : Primrec (fun j => b j - 1) := Primrec.nat_sub.comp b_primrec (.const 1)
  have hm : Machine.Predicate ≤₀ (fun l => ODE.Basin (field M H e) (ray (l+1))) := by
    refine ⟨_,hp.to_comp,fun j => ?_⟩
    change Machine.Predicate j ↔ ODE.Basin (field M H e) (ray (b j - 1 + 1))
    rw [Nat.sub_add_cancel (show 1 ≤ b j from b_pos j)]
    exact (a.basin_iff j).symm
  have hh : Index.Complete REPred (fun l => ODE.Basin (field M H e) (ray (l+1))) :=
    ⟨Euler.pre (P := fun l => ODE.Basin (field M H e) (ray l))
      (Distance.ray_complete a).1.1 Primrec.succ,
      fun _ h => (Machine.predicate_re_complete.2 h).trans hm⟩
  simp_rw [reaches_iff a]
  exact ⟨hh,hh⟩

theorem test_disk (j : ℕ) :
    closedBall (coords.symm (point j 24)) (1/1000) ⊆ region H M e ↔ Machine.Predicate j := by
  constructor
  · intro h
    have hx := mem_closedBall_self (x := coords.symm (point j 24)) (by norm_num : (0:ℝ) ≤ 1/1000)
    exact (disk a hx).mp (h hx)
  exact fun hj _ hz => (disk a hz).mpr hj

theorem disk_complete :
    Index.Complete REPred (fun j =>
      closedBall (coords.symm (point j 24)) (1/1000) ⊆ region H M e) := by
  simp_rw [test_disk a]
  exact ⟨Machine.predicate_re,fun _ h => Machine.predicate_re_complete.2 h⟩

omit a in
theorem fixed_field :
    ∃ H M e, Fixed H M e ∧
      Index.Complete REPred (fun l => ODE.Basin (field M H e) (ray (l+1))) ∧
      Index.Complete REPred (fun l => Reaches (field M H e) (ray (l+1))) ∧
      REPred (fun z : Distance.Test =>
        closedBall (coords.symm (pt z.1)) ((z.2.1:ℝ)/(z.2.2+1)) ⊆ region H M e) ∧
      RealDegree (region H M e) ∧ RealDegree (region H M e)ᶜ ∧
      RealDegree (frontier (region H M e)) := by
  obtain ⟨H,M,e,a⟩ := fixed_exists
  obtain ⟨h₁,h₂,h₃⟩ := all_upper a
  obtain ⟨hb,hr⟩ := ray_complete a
  exact ⟨H,M,e,a,hb,hr,disks a,real_degree h₁ (basin_lower a),
    real_degree h₂ (complement_lower a),real_degree h₃ (frontier_lower a)⟩

end Plane.Distance.Euclid
