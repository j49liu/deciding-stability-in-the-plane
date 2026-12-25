import Plane.OscPicard

/-!
# Open domain of the maximal flow and bounded continuation

The cutoff family gives one jointly continuous expression for the
evolution on an open neighborhood of any live point. For continuation
we use a first contact with a larger sphere.
-/

open Set Filter Topology Metric

namespace Plane.LocalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x : E} {s t : ℝ}

private theorem segment_neighborhood {v : Set ℝ} (hv : IsOpen v) (ht : uIcc 0 t ⊆ v) :
    ∀ᶠ r in 𝓝 t, uIcc 0 r ⊆ v := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (ht right_mem_uIcc))
  filter_upwards [Metric.ball_mem_nhds t hδ] with r hr
  intro u hu
  rcases (uIcc_subset_uIcc_union_uIcc (b := t) hu) with h | h
  · exact ht h
  · apply hb
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr ⊢
    rcases mem_uIcc.mp h with h | h <;> constructor <;> linarith [h.1,h.2,hr.1,hr.2]

theorem start_live (F : E → E) (x : E) : Live F x 0 := by
  refine ⟨fun t => x + t • F x,⟨by simp,?_⟩⟩
  intro t ht
  simp at ht
  subst t
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (F x)).const_add x

variable [FiniteDimensional ℝ E] [HasContDiffBump E] [CompleteSpace E]

theorem local_agreement_lip (hf : LocallyLipschitz F) (hl : Live F x t) :
    ∃ φ : E × ℝ → E, ContinuousAt φ (x,t) ∧
      HasDerivAt (fun u => φ (x,u)) (F (φ (x,t))) t ∧
      ∀ᶠ p in 𝓝 (x,t), Live F p.1 p.2 ∧ run F p.1 p.2 = φ p := by
  obtain ⟨γ,hγ⟩ := hl
  obtain ⟨B,hB⟩ := (isCompact_uIcc.image_of_continuousOn hγ.continuous).isBounded.exists_norm_le
  let R := max B 0 + 1
  let T := |t| + 1
  have hT : |t| < T := lt_add_one _
  have hR : ∀ u ∈ uIcc 0 t, ‖γ u‖ < R := by
    intro u hu
    exact (hB _ ⟨u,hu,rfl⟩).trans_lt (lt_add_of_le_of_pos (le_max_left B 0) zero_lt_one)
  obtain ⟨W⟩ := window_exists_lip hf x ((abs_nonneg t).trans_lt hT)
    (show 0 < R by unfold R; positivity)
  have he := W.same_arc hT hγ (fun u hu => (hR u hu).le)
  let D := ball x 1 ×ˢ Ioo (-T) T
  have ho : IsOpen D := isOpen_ball.prod isOpen_Ioo
  have hD : (x,t) ∈ D := ⟨mem_ball_self zero_lt_one,abs_lt.mp hT⟩
  let V := D ∩ W.curve ⁻¹' ball 0 R
  have hv : IsOpen V := W.continuous.isOpen_inter_preimage ho isOpen_ball
  have hsub : ({x}:Set E) ×ˢ uIcc 0 t ⊆ V := by
    rintro ⟨y,u⟩ ⟨hy,hu⟩
    change y = x at hy
    subst y
    exact ⟨⟨hD.1,Window.contains hT hu⟩,
      mem_ball_zero_iff.mpr (by rw [he u hu]; exact hR u hu)⟩
  obtain ⟨U,v,hU,hv',hx,hv'',huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hv hsub
  refine ⟨W.curve,W.continuous.continuousAt (ho.mem_nhds hD),?_,?_⟩
  · rw [← W.agree _ (show ‖W.curve (x,t)‖ ≤ R by
      rw [he t right_mem_uIcc]; exact (hR _ right_mem_uIcc).le)]
    exact W.solve _ hD.1 _ hD.2
  · have hnear : ∀ᶠ p in 𝓝 (x,t), p.1 ∈ U :=
      continuousAt_fst.eventually (hU.mem_nhds (hx (mem_singleton x)))
    have htime : ∀ᶠ p in 𝓝 (x,t), uIcc 0 p.2 ⊆ v :=
      continuousAt_snd.eventually (segment_neighborhood hv' hv'')
    filter_upwards [hnear,htime] with p hp hp'
    have hvp (u : ℝ) (hu : u ∈ uIcc 0 p.2) : (p.1,u) ∈ V :=
      huv (show (p.1,u) ∈ U ×ˢ v from ⟨hp,hp' hu⟩)
    have hφ := W.original (t := p.2) (y := p.1) (hvp _ left_mem_uIcc).1.1
      (fun u hu => ⟨(hvp u hu).1.2,(mem_ball_zero_iff.mp (hvp u hu).2).le⟩)
    exact ⟨⟨_,hφ⟩,hφ.value hf⟩

theorem domain_lip (hf : LocallyLipschitz F) :
    IsOpen {p : E × ℝ | Live F p.1 p.2} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨x,t⟩ h
  obtain ⟨_,_,_,he⟩ := local_agreement_lip hf (show Live F x t from h)
  exact he.mono fun _ hp => hp.1

theorem joint_lip (hf : LocallyLipschitz F) :
    ContinuousOn (fun p : E × ℝ => run F p.1 p.2) {p | Live F p.1 p.2} := by
  rintro ⟨x,t⟩ h
  obtain ⟨φ,hc,_,he⟩ := local_agreement_lip hf (show Live F x t from h)
  exact (hc.congr_of_eventuallyEq (he.mono fun _ hp => hp.2)).continuousWithinAt

theorem solves_lip (hf : LocallyLipschitz F) (hl : Live F x t) :
    HasDerivAt (run F x) (F (run F x t)) t := by
  obtain ⟨φ,_,hd,he⟩ := local_agreement_lip hf hl
  have hp : Tendsto (fun u => (x,u)) (𝓝 t) (𝓝 (x,t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he' : run F x =ᶠ[𝓝 t] (fun u => φ (x,u)) :=
    (hp.eventually he).mono fun _ hu => hu.2
  rw [he'.eq_of_nhds]
  exact hd.congr_of_eventuallyEq he'


omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [HasContDiffBump E] [CompleteSpace E] in
private theorem first_contact {r : ℝ} {γ : ℝ → E} (ht : 0 ≤ t)
    (hc : ContinuousOn γ (Icc 0 t)) (h0 : ‖γ 0‖ < r) (he : r ≤ ‖γ t‖) :
    ∃ s ∈ Icc (0:ℝ) t, ‖γ s‖ = r ∧ ∀ u ∈ Icc (0:ℝ) s, ‖γ u‖ ≤ r := by
  let K := Icc (0:ℝ) t ∩ (fun u => ‖γ u‖) ⁻¹' {r}
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht hc.norm (show r ∈ _ from ⟨h0.le,he⟩)
  obtain ⟨s,hs,hmin⟩ := hk.exists_isLeast ⟨u,hu,hu'⟩
  have hse : ‖γ s‖ = r := hs.2
  refine ⟨s,hs.1,hse,?_⟩
  intro v hv
  by_contra! hlt
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hv.1
    (hc.norm.mono (Icc_subset_Icc_right (hv.2.trans hs.1.2))) (show r ∈ _ from ⟨h0.le,hlt.le⟩)
  have hsw := hmin (show w ∈ K from ⟨⟨hw.1,(hw.2.trans hv.2).trans hs.1.2⟩,hw'⟩)
  exact hlt.ne (le_antisymm (hsw.trans hw.2) hv.2 ▸ hse.symm)

theorem continuation_lip (hf : LocallyLipschitz F) (B : ℝ)
    (hb : ∀ u, 0 ≤ u → Live F x u → ‖run F x u‖ ≤ B) (ht : 0 ≤ t) :
    Live F x t := by
  let R := max B ‖x‖ + 1
  have hR : ‖x‖ < R := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hB : B < R := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  let T := t+1
  have hT : |t| < T := by rw [abs_of_nonneg ht]; exact lt_add_one _
  obtain ⟨W⟩ := window_exists_lip hf x ((abs_nonneg t).trans_lt hT) ((norm_nonneg _).trans_lt hR)
  have hx : x ∈ ball x 1 := mem_ball_self zero_lt_one
  let γ := fun u => W.curve (x,u)
  have hc : ContinuousOn γ (Icc 0 t) := by
    rw [← uIcc_of_le ht]
    exact (W.arc hT hx).continuous
  have h0 : ‖γ 0‖ < R := by unfold γ; rw [W.start _ hx]; exact hR
  have hstay (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) : ‖γ u‖ < R := by
    by_contra! hn
    obtain ⟨s,hs,hse,hpre⟩ := first_contact hu.1 (hc.mono (Icc_subset_Icc_right hu.2)) h0 hn
    have harc : Arc F x s γ := by
      apply W.original hx
      intro v hv
      rw [uIcc_of_le hs.1] at hv
      have hm : v ∈ uIcc 0 t := mem_uIcc.mpr (.inl ⟨hv.1,hv.2.trans (hs.2.trans hu.2)⟩)
      exact ⟨Window.contains hT hm,hpre v hv⟩
    have hbound := hb s hs.1 ⟨γ,harc⟩
    rw [harc.value hf,hse] at hbound
    exact hB.not_ge hbound
  refine ⟨γ,W.original hx ?_⟩
  intro u hu
  exact ⟨Window.contains hT hu,(hstay _ (by rwa [uIcc_of_le ht] at hu)).le⟩

/-- The maximal evolution obtained from Picard–Lindelöf. -/
noncomputable def evolution_lip (hf : LocallyLipschitz F) (hz : F 0 = 0) : Evolution E where
  run := run F
  live := Live F
  initial := start_live F
  start x := by
    obtain ⟨γ,hγ⟩ := start_live F x
    exact (hγ.value hf).trans hγ.start
  origin t _ := ⟨_,zero_arc hz t⟩
  fixed t _ := (zero_arc hz t).value hf
  domain := domain_lip hf
  continuous := joint_lip hf
  existence x _ _ hs ht := live_add hf x hs ht
  evolve _ _ _ hs ht hl := evolve hf hs ht hl
  continuation _ B hb _ ht := continuation_lip hf B hb ht

theorem local_agreement (hf : ContDiff ℝ 1 F) (hl : Live F x t) :
    ∃ φ : E × ℝ → E, ContinuousAt φ (x,t) ∧
      HasDerivAt (fun u => φ (x,u)) (F (φ (x,t))) t ∧
      ∀ᶠ p in 𝓝 (x,t), Live F p.1 p.2 ∧ run F p.1 p.2 = φ p :=
  local_agreement_lip hf.locallyLipschitz hl

theorem domain (hf : ContDiff ℝ 1 F) :
    IsOpen {p : E × ℝ | Live F p.1 p.2} :=
  domain_lip hf.locallyLipschitz

theorem joint (hf : ContDiff ℝ 1 F) :
    ContinuousOn (fun p : E × ℝ => run F p.1 p.2) {p | Live F p.1 p.2} :=
  joint_lip hf.locallyLipschitz

theorem solves (hf : ContDiff ℝ 1 F) (hl : Live F x t) :
    HasDerivAt (run F x) (F (run F x t)) t :=
  solves_lip hf.locallyLipschitz hl

theorem continuation (hf : ContDiff ℝ 1 F) (B : ℝ)
    (hb : ∀ u, 0 ≤ u → Live F x u → ‖run F x u‖ ≤ B) (ht : 0 ≤ t) :
    Live F x t :=
  continuation_lip hf.locallyLipschitz B hb ht

noncomputable def evolution (hf : ContDiff ℝ 1 F) (hz : F 0 = 0) : Evolution E :=
  evolution_lip hf.locallyLipschitz hz

theorem evolution_solves_lip {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] {A : V → V} (hf : LocallyLipschitz A)
    (hz : A 0 = 0) : (evolution_lip hf hz).Solves A :=
  fun _ _ _ hl => solves_lip hf hl

theorem evolution_solves {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] {A : V → V} (hf : ContDiff ℝ 1 A) (hz : A 0 = 0) :
    (evolution hf hz).Solves A :=
  fun _ _ _ hl => solves_lip hf.locallyLipschitz hl

end Plane.LocalFlow
