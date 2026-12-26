import Mathlib

/-!
# Extracting the common power of the horizontal parameter

The order of the analytic coefficient vector gives the common power
of x. Its leading vector is nonzero, so the restriction after division
has order in y strictly below the number of coefficients.
-/
namespace Plane.Divide
open Filter Topology

theorem polynomial {m : ℕ} {c : ℝ → Fin m → ℝ}
    (hc : ∀ i, AnalyticAt ℝ (fun x => c x i) 0) :
    (∀ᶠ x in 𝓝 (0:ℝ), ∀ i, c x i = 0) ∨
    ∃ (k n : ℕ) (r : ℝ × ℝ → ℝ) (u : ℝ → ℝ), n < m ∧
      AnalyticAt ℝ r (0,0) ∧ AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧
      (∀ᶠ y in 𝓝 (0:ℝ), r (0,y) = y^n * u y) ∧
      (∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), (∑ i : Fin m, c z.1 i * z.2^i.val) = z.1^k * r z) := by
  classical
  by_cases hz : ∀ᶠ x in 𝓝 (0:ℝ), c x = 0
  · exact .inl (hz.mono fun _ h i => congrFun h i)
  right
  have ha : AnalyticAt ℝ c 0 := AnalyticAt.pi (f := fun i x => c x i) hc
  obtain ⟨k,g,hg,hg₀,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
  let S := Finset.univ.filter fun i : Fin m => g 0 i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hg₀
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hle⟩ := S.exists_min_image Fin.val hS
  have hmin (i : Fin m) (hi : g 0 i ≠ 0) : j.val ≤ i.val :=
    hle i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  let r := fun z : ℝ × ℝ => ∑ i : Fin m, g z.1 i * z.2^i.val
  let u := fun y : ℝ => ∑ i : Fin m, g 0 i * y^(i.val-j.val)
  refine ⟨k,j.val,r,u,j.isLt,?_,?_,?_,?_,?_⟩
  · apply Finset.univ.analyticAt_fun_sum
    intro i _
    have hgi : AnalyticAt ℝ (fun x => g x i) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).analyticAt _ |>.comp hg
    exact (hgi.comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow _)
  · exact Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (analyticAt_id.pow _)
  · unfold u
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),Nat.sub_self,pow_zero,mul_one]
    · exact (Finset.mem_filter.mp hj).2
    intro i _ hij
    by_cases hi : g 0 i = 0
    · rw [hi,zero_mul]
    have hlt : j.val < i.val := (hmin i hi).lt_of_ne (fun h => hij (Fin.ext h.symm))
    rw [zero_pow (Nat.sub_pos_of_lt hlt).ne',mul_zero]
  · apply Eventually.of_forall
    intro y
    unfold r u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : g 0 i = 0
    · simp only [hi,zero_mul,mul_zero]
    rw [mul_left_comm (y^j.val),← pow_add,Nat.add_sub_of_le (hmin i hi)]
  · have ht : Tendsto Prod.fst (𝓝 ((0,0) : ℝ × ℝ)) (𝓝 (0:ℝ)) :=
      continuous_fst.continuousAt
    filter_upwards [ht.eventually he] with z hz'
    unfold r
    rw [hz',sub_zero,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

end Plane.Divide
