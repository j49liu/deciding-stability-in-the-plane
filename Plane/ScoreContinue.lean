import Plane.ScoreInvariant

/-!
# A continuation criterion for planar vector fields

For any finite time T, one may clip the field outside a sufficiently
large box. Picard–Lindelöf applies to the clipped field on the entire
time interval. The a priori estimate is used only at the boundary of
the smaller moving disk. Uniqueness then glues all finite intervals.
-/
noncomputable section
namespace Plane.Escape
open Set Filter Topology Metric

def radiusSq (z : Pt) := z 0 ^ 2 + z 1 ^ 2

theorem norm_radius (z : Pt) : ‖z‖ ≤ 1 + radiusSq z := by
  rw [radiusSq,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs,abs_le]
  have h (u v : ℝ) : -(1+(u^2+v^2)) ≤ u ∧ u ≤ 1+(u^2+v^2) := by
    constructor <;> nlinarith [sq_nonneg (u-1),sq_nonneg (u+1),sq_nonneg v]
  fin_cases i
  · exact h _ _
  · rw [add_comm (z 0^2)]
    exact h _ _

def radial (F : Pt → Pt) (z : Pt) : ℝ := 2 * (z 0 * F z 0 + z 1 * F z 1)

def SlowAnnuli (F : Pt → Pt) : Prop :=
  ∀ R T : ℝ, 0 < T → ∃ a w : ℝ, R ≤ a ∧ 0 < w ∧
    ∀ z, radiusSq z ∈ Icc a (a+w) → |radial F z| < w/T

private def clip (R : ℝ) (z : Pt) (i : Fin 2) := max (-R) (min R (z i))

private theorem clip_ball {R : ℝ} (hR : 0 ≤ R) (z : Pt) : clip R z ∈ closedBall 0 R := by
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR]
  intro i
  rw [Real.norm_eq_abs,abs_le,clip]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_eq {R : ℝ} {z : Pt} (hz : ‖z‖ ≤ R) : clip R z = z := by
  funext i
  have h := (norm_le_pi_norm z i).trans hz
  rw [Real.norm_eq_abs,abs_le] at h
  rw [clip,min_eq_right h.2,max_eq_right h.1]

private theorem clip_nonexpanding (R : ℝ) (x y : Pt) :
    dist (clip R x) (clip R y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  refine le_trans ?_ (norm_le_pi_norm (x-y) i)
  rw [Pi.sub_apply,Pi.sub_apply,Real.norm_eq_abs,Real.norm_eq_abs,clip,clip]
  generalize x i = u
  generalize y i = v
  grind

private theorem clipped_curve {F : Pt → Pt} (h : LocallyLipschitz F)
    (z : Pt) {R T : ℝ} (hR : 0 ≤ R) (hT : 0 < T) :
    ∃ γ : ℝ → Pt, γ 0 = z ∧ IsIntegralCurveOn γ (fun _ => F ∘ clip R) (Icc 0 T) := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Pt) R) h.locallyLipschitzOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Pt) R).exists_bound_of_continuousOn
    h.continuous.continuousOn
  let L := Real.toNNReal B
  let a := Real.toNNReal ((L : ℝ)*T)
  have hp : IsPicardLindelof (fun _ => F ∘ clip R)
      (⟨0,left_mem_Icc.mpr hT.le⟩ : Icc (0:ℝ) T) z a 0 L K := by
    refine ⟨fun _ _ => ?_,fun _ _ => continuousOn_const,fun _ _ x _ => ?_,?_⟩
    · apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      exact (hK.dist_le_mul _ (clip_ball hR x) _ (clip_ball hR y)).trans
        (mul_le_mul_of_nonneg_left (clip_nonexpanding R x y) K.coe_nonneg)
    · exact (hB _ (clip_ball hR x)).trans (Real.le_coe_toNNReal _)
    · simp [a,hT.le,mul_nonneg L.coe_nonneg hT.le]
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

variable {F : Pt → Pt} {z : Pt} {T : ℝ} {γ : ℝ → Pt}

theorem finite_curve (h : LocallyLipschitz F) (hs : SlowAnnuli F) (z : Pt) (hT : 0 < T) :
    ∃ γ : ℝ → Pt, γ 0 = z ∧ IsIntegralCurveOn γ (fun _ => F) (Icc 0 T) := by
  obtain ⟨a,w,ha,hw,hb⟩ := hs (radiusSq z) T hT
  have h₀ : 0 ≤ a := (show 0 ≤ radiusSq z by unfold radiusSq; positivity).trans ha
  let R := 1+(a+w)
  obtain ⟨γ,hz,hγ⟩ := clipped_curve h z (show 0 ≤ R by unfold R; positivity) hT
  let f (t : ℝ) := radiusSq (γ t)
  let g (t : ℝ) := radial (F ∘ clip R) (γ t)
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt f (g t) (Icc 0 T) t := by
    have h₁ := hasDerivWithinAt_pi.mp (hγ t ht)
    convert! ((h₁ 0).pow 2).add ((h₁ 1).pow 2) using 1
    simp [g,radial]
    ring
  have hB (t : ℝ) : HasDerivAt (fun t => a + (w/T)*t) (w/T) t := by
    simpa using ((hasDerivAt_id' t).const_mul (w/T)).const_add a
  have ht (t : ℝ) (ht : t ∈ Icc 0 T) : a + w/T*t ∈ Icc a (a+w) := by
    have hq := div_pos hw hT
    exact ⟨le_add_of_nonneg_right (mul_nonneg hq.le ht.1),
      add_le_add_right ((mul_le_mul_of_nonneg_left ht.2 hq.le).trans_eq
        (div_mul_cancel₀ _ hT.ne')) _⟩
  have hf : ∀ ⦃t⦄, t ∈ Icc 0 T → f t ≤ a+w/T*t := by
    refine image_le_of_deriv_right_lt_deriv_boundary
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (show f 0 ≤ a + w/T*0 by simp [f,hz,ha]) hB ?_
    intro t h₁ heq
    have h₂ : f t ∈ Icc a (a+w) := heq.symm ▸ ht t (Ico_subset_Icc_self h₁)
    have hc : clip R (γ t) = γ t := clip_eq
      ((norm_radius _).trans (add_le_add_right h₂.2 1))
    simpa only [g,radial,Function.comp_apply,hc] using (abs_lt.mp (hb _ h₂)).2
  refine ⟨γ,hz,fun t ht' => ?_⟩
  have hc : clip R (γ t) = γ t := clip_eq
    ((norm_radius _).trans (add_le_add_right ((hf ht').trans (ht t ht').2) 1))
  simpa only [Function.comp_apply,hc] using hγ t ht'


private theorem unique_arc {η : ℝ → Pt} (h : LocallyLipschitz F)
    (hγ : IsIntegralCurveOn γ (fun _ => F) (Icc 0 T))
    (hη : IsIntegralCurveOn η (fun _ => F) (Icc 0 T)) (h₀ : γ 0 = η 0) :
    EqOn γ η (Icc 0 T) := by
  let S := γ '' Icc 0 T ∪ η '' Icc 0 T
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hη.continuousOn)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    h.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
    (s := fun _ => S) (K := K) (fun _ _ => hK) hγ.continuousOn
    (fun t ht => (hγ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) hη.continuousOn
    (fun t ht => (hη t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) h₀

theorem forward_solves (h : LocallyLipschitz F) (hs : SlowAnnuli F) (z : Pt) :
    ∃ γ, ODE.Solves F z γ := by
  choose ψ h₀ hψ using fun t : ℝ =>
    finite_curve h hs z (show 0 < |t|+1 by positivity)
  let γ (t : ℝ) := ψ t t
  have heq (t u : ℝ) (hu : u ∈ Icc 0 (|t|+1)) : γ u = ψ t u := by
    have ht : u ≤ |u|+1 := by linarith [le_abs_self u]
    exact unique_arc h ((hψ u).mono (Icc_subset_Icc_right ht))
      ((hψ t).mono (Icc_subset_Icc_right hu.2)) ((h₀ u).trans (h₀ t).symm)
      (right_mem_Icc.mpr hu.1)
  refine ⟨γ,h₀ 0,fun t ht => ?_⟩
  have hI : t ∈ Ico 0 (|t|+1) := ⟨ht,by linarith [le_abs_self t]⟩
  have hn : Icc 0 (|t|+1) ∈ 𝓝[Ici 0] t := by
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds hI.2)
  rw [heq t t (Ico_subset_Icc_self hI)]
  exact ((hψ t t (Ico_subset_Icc_self hI)).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq_of_mem
    (Filter.mem_of_superset hn (fun u => heq t u)) ht

theorem SlowAnnuli.neg (h : SlowAnnuli F) : SlowAnnuli (-F) := by
  intro R T hT
  obtain ⟨a,w,ha,hw,hd⟩ := h R T hT
  refine ⟨a,w,ha,hw,fun z hz => ?_⟩
  have he : radial (-F) z = - radial F z := by simp [radial]; ring
  rw [he,abs_neg]
  exact hd z hz


theorem global_curve (h : LocallyLipschitz F) (hs : SlowAnnuli F) (z : Pt) :
    ∃ γ, γ 0 = z ∧ IsIntegralCurve γ (fun _ => F) := by
  obtain ⟨γ,hγ⟩ := forward_solves h hs z
  obtain ⟨η,hη⟩ := forward_solves h.neg hs.neg z
  let α (t : ℝ) := if 0 ≤ t then γ t else η (-t)
  have h₀ : α 0 = z := by simp [α,hγ.1]
  have hr : IsIntegralCurveOn α (fun _ => F) (Ici 0) := by
    intro t ht
    have he : EqOn α γ (Ici 0) := fun _ hu => ite_eq_left hu
    rw [he ht]
    exact (hγ.2 t ht).congr_of_mem he ht
  have hl : IsIntegralCurveOn α (fun _ => F) (Iic 0) := by
    have he : EqOn α (fun t => η (-t)) (Iic 0) := by
      intro t ht
      rcases (show t ≤ 0 from ht).eq_or_lt with rfl|ht'
      · simpa [hη.1]
      · exact ite_eq_right ht'.not_ge
    have hd : IsIntegralCurveOn (fun t => η (-t)) (fun _ => F) (Iic 0) := by
      simpa [Function.comp_def, Pi.smul_def, Pi.neg_def, Iic] using hη.2.comp_mul (-1)
    intro t ht
    rw [he ht]
    exact (hd t ht).congr_of_mem he ht
  refine ⟨α,h₀,fun t => ?_⟩
  rcases lt_trichotomy t 0 with ht|ht|ht
  · exact (hl _ ht.le).hasDerivAt (Iic_mem_nhds ht)
  · subst t
    have hder := (hl 0 (mem_Iic.mpr le_rfl)).union (hr 0 (mem_Ici.mpr le_rfl))
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at hder
    exact hder
  · exact (hr _ ht.le).hasDerivAt (Ici_mem_nhds ht)

end Plane.Escape
