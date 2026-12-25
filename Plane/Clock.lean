import Mathlib

/-!
# Positive changes of speed on a complete orbit

We compare trajectories on each compact time interval. A finite limit for the
new clock would put its image in a compact part of the original orbit. There
the speed factor has a positive minimum, which forces the clock to diverge.
-/

namespace Plane.TimeChange
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem coincide {F : E → E} (hF : LocallyLipschitz F)
    {g : ℝ → ℝ} (hg : Continuous g) {X Z : ℝ → E} (he : X 0 = Z 0)
    (hx : ∀ t, 0 ≤ t → HasDerivAt X (g t • F (X t)) t)
    (hz : ∀ t, 0 ≤ t → HasDerivAt Z (g t • F (Z t)) t)
    (T : ℝ) (hT : 0 ≤ T) : X T = Z T := by
  have hxc : ContinuousOn X (Icc 0 T) :=
    fun t ht => (hx t ht.1).continuousAt.continuousWithinAt
  have hzc : ContinuousOn Z (Icc 0 T) :=
    fun t ht => (hz t ht.1).continuousAt.continuousWithinAt
  let S := X '' Icc 0 T ∪ Z '' Icc 0 T
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hxc).union
    (isCompact_Icc.image_of_continuousOn hzc)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hF.locallyLipschitzOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    hg.continuousOn
  have hl (t : ℝ) (ht : t ∈ Ico 0 T) :
      LipschitzOnWith (B.toNNReal * K) (fun z => g t • F z) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx' y hy'
    rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul ((hB t (Ico_subset_Icc_self ht)).trans (Real.le_coe_toNNReal B))
      (hK.dist_le_mul x hx' y hy') dist_nonneg (by positivity)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t z => g t • F z)
    (s := fun _ => S) hl hxc (fun t ht => (hx t ht.1).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) hzc
    (fun t ht => (hz t ht.1).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) he (right_mem_Icc.mpr hT)

theorem clock {F : E → E} (hF : LocallyLipschitz F) {c : E → ℝ} (hc : Continuous c)
    (hp : ∀ x, 0 < c x) {X Y : ℝ → E} (he : X 0 = Y 0)
    (hx : ∀ t, 0 ≤ t → HasDerivAt X (c (X t) • F (X t)) t)
    (hy : IsIntegralCurve Y (fun _ => F)) :
    ∃ τ : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ τ t ∧ X t = Y (τ t)) ∧ Tendsto τ atTop atTop := by
  have hxc : ContinuousOn X (Ici 0) :=
    fun t ht => (hx t ht).continuousAt.continuousWithinAt
  let g (t : ℝ) := c (X (max 0 t))
  have hg : Continuous g := hc.comp (hxc.comp_continuous
    (continuous_const.max continuous_id) (fun t => le_max_left 0 t))
  have hg' (t : ℝ) (ht : 0 ≤ t) : g t = c (X t) := by simp [g,max_eq_right ht]
  let τ (t : ℝ) := ∫ u in (0 : ℝ)..t, g u
  have hτ (t : ℝ) : HasDerivAt τ (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hm : Monotone τ := monotone_of_hasDerivAt_nonneg hτ (fun _ => (hp _).le)
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ τ t := hτ0 ▸ hm ht
  have heq (t : ℝ) (ht : 0 ≤ t) : X t = Y (τ t) := by
    exact coincide hF hg (Z := Y ∘ τ) (by simpa [hτ0] using he)
      (fun s hs => by rw [hg' s hs]; exact hx s hs)
      (fun s _ => HasDerivAt.scomp s (hy (τ s)) (hτ s)) t ht
  refine ⟨τ,fun t ht => ⟨hn t ht,heq t ht⟩,hm.tendsto_atTop_atTop ?_⟩
  intro R
  by_contra! hR
  have hR0 : 0 < R := hτ0 ▸ hR 0
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hR0.le)
    (hc.comp hy.continuous).continuousOn
  obtain ⟨T,hT⟩ := exists_gt (R / c (Y s))
  have hT0 := lt_trans (div_pos hR0 (hp _)) hT
  have hτc : Continuous τ := continuous_iff_continuousAt.mpr (fun t => (hτ t).continuousAt)
  obtain ⟨u,hu,hd⟩ := exists_hasDerivAt_eq_slope τ g hT0 hτc.continuousOn (fun t _ => hτ t)
  rw [hτ0,sub_zero,sub_zero,hg' u hu.1.le,heq u hu.1.le] at hd
  have hb : c (Y s) ≤ c (Y (τ u)) := hs ⟨hn u hu.1.le,(hR _).le⟩
  have h₁ := (le_div_iff₀ hT0).mp (hb.trans_eq hd)
  have h₂ := (div_lt_iff₀ (hp (Y s))).mp hT
  linarith [hR T]

end Plane.TimeChange
