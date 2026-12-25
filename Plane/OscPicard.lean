import Plane.OscArc

/-!
# Compactly supported fields and continuous dependence

A smooth map with compact support agrees with the identity on a prescribed ball.
The truncated field is globally Lipschitz and bounded, so Picard–Lindelöf
gives a continuous family of solutions on any fixed finite time window.
-/

open Set Filter Metric Topology

namespace Plane.LocalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x : E} {T R t : ℝ} {γ : ℝ → E}

/-- A continuous family of longer solutions of a truncated vector field. -/
structure Window (F : E → E) (x : E) (T R : ℝ) where
  field : E → E
  lip : LocallyLipschitz field
  agree : ∀ z, ‖z‖ ≤ R → field z = F z
  curve : E × ℝ → E
  start : ∀ y ∈ ball x 1, curve (y,0) = y
  solve : ∀ y ∈ ball x 1, ∀ u ∈ Ioo (-T) T,
    HasDerivAt (fun s => curve (y,s)) (field (curve (y,u))) u
  continuous : ContinuousOn curve (ball x 1 ×ˢ Ioo (-T) T)

theorem window_exists_lip [FiniteDimensional ℝ E] [HasContDiffBump E] [CompleteSpace E]
    (hf : LocallyLipschitz F) (x : E) (hT : 0 < T) (hR : 0 < R) :
    Nonempty (Window F x T R) := by
  let χ : ContDiffBump (0:E) := ⟨R,R+1,hR,lt_add_one _⟩
  let ψ := (χ : E → ℝ) • (id : E → E)
  have hψ : ContDiff ℝ 1 ψ := χ.contDiff.smul contDiff_id
  have hc : HasCompactSupport ψ := χ.hasCompactSupport.smul_right
  obtain ⟨M,hM⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hψ one_ne_zero
  have hcomp := hc.isCompact_range hψ.continuous
  obtain ⟨D,hD⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hcomp hf.locallyLipschitzOn
  let G := F ∘ ψ
  let K := D*M
  have hK : LipschitzWith K G := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [show K = D*M from rfl,NNReal.coe_mul,mul_assoc]
    exact (hD.dist_le_mul _ (mem_range_self u) _ (mem_range_self v)).trans
      (mul_le_mul_of_nonneg_left (hM.dist_le_mul _ _) D.coe_nonneg)
  obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuousOn hf.continuous.continuousOn
  let L := Real.toNNReal B
  let a := Real.toNNReal (1+(L:ℝ)*T)
  have hp : IsPicardLindelof (fun _ => G)
      (⟨0,neg_nonpos.mpr hT.le,hT.le⟩ : Icc (-T) T) x a 1 L K := by
    refine ⟨fun _ _ => hK.lipschitzOnWith,fun _ _ => continuousOn_const,
      fun _ _ z _ => (hB _ (mem_range_self z)).trans (Real.le_coe_toNNReal _),?_⟩
    simp [a,add_comm, mul_nonneg L.coe_nonneg hT.le]
  obtain ⟨φ,hφ,hcont⟩ := hp.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hb : ball x 1 ⊆ closedBall x ((1:NNReal):ℝ) := by
    simpa using (ball_subset_closedBall (x := x) (ε := (1:ℝ)))
  refine ⟨G,hK.locallyLipschitz,?_,φ,fun _ hy => (hφ _ (hb hy)).1,?_,
    hcont.mono (prod_mono hb Ioo_subset_Icc_self)⟩
  · intro z hz
    have he := χ.one_of_mem_closedBall (x := z) (mem_closedBall_zero_iff.mpr hz)
    simp [G,ψ,he]
  · intro y hy u hu
    exact ((hφ y (hb hy)).2 u (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)

theorem window_exists [FiniteDimensional ℝ E] [HasContDiffBump E] [CompleteSpace E]
    (hf : ContDiff ℝ 1 F) (x : E) (hT : 0 < T) (hR : 0 < R) :
    Nonempty (Window F x T R) :=
  window_exists_lip hf.locallyLipschitz x hT hR

namespace Window

theorem contains (ht : |t| < T) : uIcc 0 t ⊆ Ioo (-T) T := by
  have hT := (abs_nonneg t).trans_lt ht
  intro u hu
  rcases mem_uIcc.mp hu with h | h <;> constructor <;>
    linarith [h.1,h.2,(abs_lt.mp ht).1,(abs_lt.mp ht).2]

theorem arc (W : Window F x T R) (ht : |t| < T) {y : E} (hy : y ∈ ball x 1) :
    Arc W.field y t (fun u => W.curve (y,u)) :=
  ⟨W.start y hy,fun u hu => W.solve _ hy u (contains ht hu)⟩

theorem original (W : Window F x T R) {y : E} (hy : y ∈ ball x 1)
    (hb : ∀ u ∈ uIcc 0 t, u ∈ Ioo (-T) T ∧ ‖W.curve (y,u)‖ ≤ R) :
    Arc F y t (fun u => W.curve (y,u)) := by
  refine ⟨W.start _ hy,fun u hu => ?_⟩
  rw [← W.agree _ (hb u hu).2]
  exact W.solve _ hy _ (hb u hu).1

theorem same_arc (W : Window F x T R) (ht : |t| < T) (h : Arc F x t γ)
    (hb : ∀ u ∈ uIcc 0 t, ‖γ u‖ ≤ R) :
    ∀ u ∈ uIcc 0 t, W.curve (x,u) = γ u := by
  have h' : Arc W.field x t γ :=
    ⟨h.start,fun u hu => by rw [W.agree _ (hb _ hu)]; exact h.solve _ hu⟩
  exact (W.arc ht (mem_ball_self zero_lt_one)).unique h' W.lip

end Window
end Plane.LocalFlow
