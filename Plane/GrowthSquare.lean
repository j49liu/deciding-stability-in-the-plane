import Plane.GrowthMinimum

/-! # The planar scalar inequality in the maximum norm -/
noncomputable section
namespace Plane.Growth
open Set Filter Topology

variable {f : ℝ × ℝ → ℝ}

def Alone (f : ℝ × ℝ → ℝ) :=
  ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), f z = 0 → z = (0,0)

theorem regular (h : Alone f) : ¬ (fun y : ℝ => f (0,y)) =ᶠ[𝓝 0] 0 := by
  intro hs
  have ht : Tendsto (fun y : ℝ => ((0:ℝ),y)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h₁ := ((ht.eventually h).and hs).filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨y,⟨hy,hf⟩,hy'⟩ := (h₁.and self_mem_nhdsWithin).exists
  exact (mem_Ioi.mp hy').ne' (congrArg Prod.snd (hy hf))

theorem side (ha : AnalyticAt ℝ f (0,0)) (hz : f (0,0) = 0) (hi : Alone f) :
    ∃ n : ℕ, ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), |z.2| ≤ |z.1| → |z.1|^n ≤ |f z| := by
  obtain ⟨m,c,u,hc,_,hu,h₀,h⟩ := exists_weierstrass ha (regular hi)
  change ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), f z = monic c z.1 z.2 * u z at h
  have hz' : monic c 0 0 = 0 := (mul_eq_zero.mp
    (h.self_of_nhds.symm.trans hz)).resolve_right h₀
  have hm : 0 < m := by
    by_contra! hneg
    have he : m = 0 := by omega
    subst m
    simp [monic] at hz'
  have hc' : Coefficients c := fun i =>
    ((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).analyticAt _).comp hc
  obtain ⟨n,hn⟩ := square_minimum hc' hm hz'
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (h.and hi)
  have ht : Tendsto Prod.fst (𝓝 ((0,0) : ℝ × ℝ)) (𝓝 0) := continuousAt_fst.tendsto
  have hl : ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), |z.1| < |u z| :=
    ht.abs.eventually_lt hu.continuousAt.abs.tendsto (by simpa using abs_pos.mpr h₀)
  have hr' : ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), |z.1| < r :=
    ht.abs.eventually (gt_mem_nhds (by simpa using hr))
  refine ⟨n+1,?_⟩
  filter_upwards [ht.eventually hn,h,hl,hr'] with z hv hz'' hu' hr'' hy
  by_cases hx : z.1 = 0
  · simp [hx]
  have hne (v : ℝ) (hv' : |v| ≤ |z.1|) : monic c z.1 v ≠ 0 := by
    intro hzero
    have hdist : dist (z.1,v) ((0,0) : ℝ × ℝ) < r := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,max_eq_left hv']
      exact hr''
    obtain ⟨hq,hp⟩ := he hdist
    exact hx (congrArg Prod.fst (hp (by rw [hq,hzero,zero_mul])))
  rw [pow_succ,hz'',abs_mul]
  exact mul_le_mul (hv hne _ hy) hu'.le (abs_nonneg _) (abs_nonneg _)

theorem plane (ha : AnalyticAt ℝ f (0,0)) (hz : f (0,0) = 0) (hi : Alone f) :
    ∃ n : ℕ, ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), ‖z‖^n ≤ |f z| := by
  have hs : AnalyticAt ℝ (Prod.swap : ℝ × ℝ → ℝ × ℝ) (0,0) :=
    analyticAt_snd.prod analyticAt_fst
  have ht : Tendsto (Prod.swap : ℝ × ℝ → ℝ × ℝ) (𝓝 (0,0)) (𝓝 (0,0)) :=
    hs.continuousAt.tendsto
  have hi' : Alone (f ∘ Prod.swap) := by
    filter_upwards [ht.eventually hi] with z h he using Prod.swap_injective (h he)
  obtain ⟨n,hn⟩ := side ha hz hi
  obtain ⟨m,hm⟩ := side (ha.comp_of_eq hs rfl) hz hi'
  refine ⟨n+m,?_⟩
  have h₁ : ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), ‖z‖ < 1 :=
    continuousAt_id.norm.tendsto.eventually (gt_mem_nhds (by simp))
  filter_upwards [hn,ht.eventually hm,h₁] with z hx hy h
  rcases le_total |z.2| |z.1| with he|he
  · refine (pow_le_pow_of_le_one (norm_nonneg _) h.le (Nat.le_add_right n m)).trans ?_
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_eq_left he]
    exact hx he
  · refine (pow_le_pow_of_le_one (norm_nonneg _) h.le (Nat.le_add_left m n)).trans ?_
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_eq_right he]
    exact hy he

end Plane.Growth
