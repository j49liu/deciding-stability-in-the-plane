import Plane.FocusDisk

/-! # A holomorphic solution operator on a short time interval -/

noncomputable section
namespace Plane.Return.Focus.Disk
open Metric Set Topology Filter
open scoped NNReal

structure Box (f : ℝ → ℂ → ℂ) (a b : ℝ) (x : ℂ) (r d L K : ℝ≥0) : Prop where
  order : a ≤ b
  small : (L:ℝ) * (b-a) ≤ r - (d:ℝ)
  pos : 0 < (d:ℝ)
  bound : ∀ t ∈ Icc a b, ∀ y ∈ closedBall x (r:ℝ), ‖f t y‖ ≤ L
  full : ∀ t ∈ Icc a b, LipschitzOnWith K (f t) (closedBall x (2*r:ℝ))
  lip : ∀ t ∈ Icc a b, LipschitzOnWith K (f t) (closedBall x (r:ℝ))
  time : ∀ y ∈ closedBall x (r:ℝ), LipschitzOnWith K (fun t => f t y) (Icc a b)
  hol : ∀ t ∈ Icc a b, ∀ y ∈ closedBall x (r:ℝ), AnalyticAt ℂ (f t) y

namespace Box
variable {f : ℝ → ℂ → ℂ} {a b : ℝ} {x : ℂ} {r d L K : ℝ≥0}
  (h : Box f a b x r d L K)

include h

theorem lifted {t : ℝ} (ht : t ∈ Icc a b) {g : A} (hg : g ∈ closedBall (cst x) (r:ℝ))
    (z : D) : (lift (f t) g).val z = f t (g.val z) :=
  lift_apply (fun y => h.hol t ht _ (mem hg y)) z

theorem picard :
    IsPicardLindelof (fun t => lift (f t)) (⟨a,left_mem_Icc.mpr h.order⟩ : Icc a b)
      (cst x) r d L K where
  lipschitzOnWith t ht := by
    apply LipschitzOnWith.of_dist_le_mul
    intro g hg j hj
    change dist (lift (f t) g).val (lift (f t) j).val ≤ _
    rw [ContinuousMap.dist_le (by positivity)]
    intro z
    rw [h.lifted ht hg,h.lifted ht hj]
    exact ((h.lip _ ht).dist_le_mul _ (mem hg z) _ (mem hj z)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist z) K.coe_nonneg)
  continuousOn g hg := by
    apply LipschitzOnWith.continuousOn (K := K)
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    change dist (lift (f t) g).val (lift (f s) g).val ≤ _
    rw [ContinuousMap.dist_le (by positivity)]
    intro z
    rw [h.lifted ht hg,h.lifted hs hg]
    exact (h.time _ (mem hg z)).dist_le_mul t ht s hs
  norm_le t ht g hg := by
    change ‖(lift (f t) g).val‖ ≤ _
    rw [ContinuousMap.norm_le _ L.coe_nonneg]
    intro z
    rw [h.lifted ht hg]
    exact h.bound _ ht _ (mem hg z)
  mul_max_le := by
    simpa [max_eq_left (sub_nonneg.mpr h.order)] using h.small

/-- Use the fixed point in the Picard ball to retain its range bound. -/
theorem solve :
    ∃ α : ℝ → A, α a = seed x d ∧
      ∀ t ∈ Icc a b, α t ∈ closedBall (cst x) (r:ℝ) ∧
        HasDerivWithinAt α (lift (f t) (α t)) (Icc a b) t := by
  have hp := h.picard
  have hs := seed_mem x d.coe_nonneg
  obtain ⟨α,hα⟩ := _root_.ODE.FunSpace.exists_isFixedPt_next hp hs
  refine ⟨α.compProj,?_,fun t ht => ⟨α.compProj_mem_closedBall hp.mul_max_le,?_⟩⟩
  · change α.compProj (⟨a,left_mem_Icc.mpr h.order⟩ : Icc a b).val = _
    rw [_root_.ODE.FunSpace.compProj_val,← hα,_root_.ODE.FunSpace.next_apply₀]
  · apply _root_.ODE.hasDerivWithinAt_picard_Icc (left_mem_Icc.mpr h.order)
      hp.continuousOn_uncurry α.continuous_compProj.continuousOn
      (fun _ _ => α.compProj_mem_closedBall hp.mul_max_le) (seed x d) ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [_root_.ODE.FunSpace.compProj_of_mem ht', _root_.ODE.FunSpace.next_apply]

/-- At the first possible failure of uniqueness, both paths lie in
the larger Lipschitz ball. Right uniqueness extends equality. -/
theorem unique {u v : ℝ → ℂ}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (f t (u t)) (Icc a b) t)
    (hb : ∀ t ∈ Icc a b, u t ∈ closedBall x (r:ℝ))
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (f t (v t)) t)
    (ha : u a = v a) : u b = v b := by
  have hc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousWithinAt
  have hd : ContinuousOn v (Icc a b) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  have he : IsClosed ({t | u t = v t} ∩ Icc a b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq hc hd
  refine (he.Icc_subset_of_forall_mem_nhdsWithin ha ?_) (right_mem_Icc.mpr h.order)
  rintro t ⟨het,ht⟩
  have ht' := Ico_subset_Icc_self ht
  have hr : (r:ℝ) < 2*r := by
    have hp := mul_nonneg L.coe_nonneg (sub_nonneg.mpr h.order)
    linarith [h.small,h.pos]
  have hbt : v t ∈ ball x (2*r:ℝ) := by
    rw [← show u t = v t from het]
    exact closedBall_subset_ball hr (hb t ht')
  have hright : Icc t b ∩ (v ⁻¹' ball x (2*r:ℝ)) ∈ 𝓝[>] t :=
    inter_mem (nhdsWithin_mono _ Ioi_subset_Ici_self (Icc_mem_nhdsGE ht.2))
      (mem_nhdsWithin_of_mem_nhds ((hv t ht').continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds hbt)))
  obtain ⟨s,hs,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hright
  have hsb := (hsub (right_mem_Ioc.mpr hs)).1.2
  have hin : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1 hsb
  have hvb : ∀ w ∈ Ico t s, v w ∈ closedBall x (2*r:ℝ) := by
    intro w hw
    rcases hw.1.eq_or_lt with hew|hew
    · rw [← hew]; exact ball_subset_closedBall hbt
    exact ball_subset_closedBall (hsub ⟨hew,hw.2.le⟩).2
  have huc (w : ℝ) (hw : w ∈ Ico t s) : HasDerivWithinAt u (f w (u w)) (Ici w) w :=
    (hu w (hin (Ico_subset_Icc_self hw))).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hw.2) ((Icc_subset_Icc_left hw.1).trans hin))
  have heq := ODE_solution_unique_of_mem_Icc_right
    (s := fun _ => closedBall x (2*r:ℝ)) (fun w hw => h.full w (hin (Ico_subset_Icc_self hw)))
    (hc.mono hin) huc (fun w hw => closedBall_subset_closedBall hr.le
      (hb w (hin (Ico_subset_Icc_self hw)))) (hd.mono hin)
    (fun w hw => (hv w (hin (Ico_subset_Icc_self hw))).hasDerivWithinAt) hvb het
  exact mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨s,hs,fun _ hw => heq (Ioc_subset_Icc_self hw)⟩

theorem endpoint :
    ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q (ball x (d:ℝ)) ∧
      ∀ v : ℝ → ℂ, v a ∈ ball x (d:ℝ) →
      (∀ t ∈ Icc a b, HasDerivAt v (f t (v t)) t) → q (v a) = v b := by
  obtain ⟨α,ha,hα⟩ := h.solve
  let k (y : ℂ) := (y-x)/(d:ℂ)
  have hk {y : ℂ} (hy : y ∈ ball x (d:ℝ)) : k y ∈ ball (0:ℂ) 1 := by
    unfold k
    rw [mem_ball,dist_zero_right,norm_div]
    rw [Complex.norm_real,Real.norm_of_nonneg d.coe_nonneg,div_lt_one h.pos]
    rwa [mem_ball,dist_eq_norm] at hy
  have hd : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.pos.ne'
  refine ⟨val (α b) ∘ k,fun y hy => (analytic _ _ (hk hy)).comp
    ((analyticAt_id.sub analyticAt_const).div analyticAt_const hd),?_⟩
  intro v hv hv'
  let z := k (v a)
  let u (t : ℝ) := val (α t) z
  have hu (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt u (f t (u t)) (Icc a b) t := by
    have hd' := (ev z).hasFDerivAt.comp_hasDerivWithinAt t (hα t ht).2
    change HasDerivWithinAt u ((lift (f t) (α t)).val (clip z)) (Icc a b) t at hd'
    rw [h.lifted ht (hα t ht).1] at hd'
    exact hd'
  refine h.unique hu (fun t ht => mem (hα t ht).1 (clip z)) hv' ?_
  change (α a).val (clip z) = _
  rw [ha]
  change x + (d:ℂ)*(clip z).val = _
  rw [clip_eq (ball_subset_closedBall (hk hv))]
  unfold k
  field_simp
  ring

end Box
end Plane.Return.Focus.Disk
