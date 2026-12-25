import Plane.LoopRays

/-!
# Joining two arcs at their common endpoint

Each arc is parameterized by the real line. The increasing change of
time on either side of zero brings their common endpoint to time zero.
The resulting loop inherits the orientation of all transverse crossings.
-/
noncomputable section
namespace Plane.Transverse.Pole
open Filter Set Topology

def Oriented (γ : ℝ → ℂ) (b : ℝ) : Prop :=
  ∀ t, (γ t).im = 0 → (γ t).re ∈ Ioo 0 b → ∀ᶠ s in 𝓝 t,
    (s < t → (γ s).im < 0) ∧ (t < s → 0 < (γ s).im)

private def τ (t : ℝ) := t + -t⁻¹

private theorem increasing_left : StrictMonoOn τ (Iio 0) := by
  intro s hs t ht h
  exact add_lt_add h (neg_lt_neg ((inv_lt_inv_of_neg ht hs).mpr h))

private theorem increasing_right : StrictMonoOn τ (Ioi 0) := by
  intro s hs t ht h
  exact add_lt_add h (neg_lt_neg ((inv_lt_inv₀ ht hs).mpr h))

private theorem continuous_time {t : ℝ} (ht : t ≠ 0) : ContinuousAt τ t := by
  unfold τ
  fun_prop (disch := assumption)

private theorem late {s : ℝ} (hs : 0 < s) : ∃ t : ℝ, s < t ∧ τ t = s := by
  have hc : ContinuousOn τ (Icc 1 (s+1)) := fun t ht =>
    (continuous_time (zero_lt_one.trans_le ht.1).ne').continuousWithinAt
  have hp : 1 ≤ s+1 := by linarith
  have h : s ∈ Icc (τ 1) (τ (s+1)) := by
    constructor
    · simpa [τ] using hs.le
    · unfold τ
      linarith [inv_le_one_of_one_le₀ hp]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hp hc h
  exact ⟨t,he ▸ (show τ t < t from
    add_lt_of_neg_right _ (neg_neg_of_pos (inv_pos.mpr (zero_lt_one.trans_le ht.1)))),he⟩

private def weld (α β : ℝ → ℂ) (p : ℂ) (t : ℝ) :=
  if t < 0 then α (τ t) else if 0 < t then β (τ t) else p

variable {α β : ℝ → ℂ} {p : ℂ} {s t : ℝ}

private theorem left (h : t < 0) : weld α β p t = α (τ t) :=
  ite_eq_left h

private theorem right (h : 0 < t) : weld α β p t = β (τ t) := by
  simp [weld,h,h.not_gt]

private theorem cont (ha : Continuous α) (hb : Continuous β)
    (hat : Tendsto α atTop (𝓝 p)) (hbb : Tendsto β atBot (𝓝 p)) :
    Continuous (weld α β p) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (ha.continuousAt.comp (continuous_time ht.ne)).congr
      ((gt_mem_nhds ht : ∀ᶠ s in 𝓝 t, s < 0).mono fun _ h => (left h).symm)
  · rw [continuousAt_iff_continuous_left_right,← continuousWithinAt_Iio_iff_Iic,
      ← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,ContinuousWithinAt,
      show weld α β p 0 = p by simp [weld]]
    constructor
    · have h : Tendsto τ (𝓝[<] 0) atTop :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add_atTop
          (tendsto_neg_atBot_atTop.comp tendsto_inv_nhdsLT_zero)
      exact (hat.comp h).congr' (Eventually.mono self_mem_nhdsWithin fun _ h' => (left h').symm)
    · have h : Tendsto τ (𝓝[>] 0) atBot :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add_atBot
          (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
      exact (hbb.comp h).congr' (Eventually.mono self_mem_nhdsWithin fun _ h' => (right h').symm)
  · exact (hb.continuousAt.comp (continuous_time ht.ne')).congr
      ((lt_mem_nhds ht : ∀ᶠ s in 𝓝 t, 0 < s).mono fun _ h => (right h).symm)

private theorem inj (hai : Function.Injective α) (hbi : Function.Injective β)
    (hab : ∀ s t, α s ≠ β t) (hap : ∀ s, α s ≠ p) (hbp : ∀ t, β t ≠ p) :
    Function.Injective (weld α β p) := by
  intro s t h
  have he : weld α β p 0 = p := by simp [weld]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [left hs] at h
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [left ht] at h
      exact increasing_left.injOn hs ht (hai h)
    · exact (hap _ (h.trans he)).elim
    · exact (hab _ _ (h.trans (right ht))).elim
  · rw [he] at h
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact (hap _ ((left ht).symm.trans h.symm)).elim
    · rfl
    · exact (hbp _ ((right ht).symm.trans h.symm)).elim
  · rw [right hs] at h
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact (hab _ _ ((left ht).symm.trans h.symm)).elim
    · exact (hbp _ (h.trans he)).elim
    · rw [right ht] at h
      exact increasing_right.injOn hs ht (hbi h)

private theorem oriented {b : ℝ} (ha : Oriented α b) (hb : Oriented β b)
    (hp : p.re < 0) : Oriented (weld α β p) b := by
  intro t him hre
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [left ht] at him hre
    filter_upwards [(continuous_time ht.ne).eventually (ha _ him hre),gt_mem_nhds ht]
      with s h hs
    rw [left hs]
    exact ⟨fun h' => h.1 (increasing_left hs ht h'),fun h' => h.2 (increasing_left ht hs h')⟩
  · simp [weld] at hre
    exact (hp.not_ge hre.1.le).elim
  · rw [right ht] at him hre
    filter_upwards [(continuous_time ht.ne').eventually (hb _ him hre),lt_mem_nhds ht]
      with s h hs
    rw [right hs]
    exact ⟨fun h' => h.1 (increasing_right hs ht h'),fun h' => h.2 (increasing_right ht hs h')⟩

theorem no_recurrence_pair (ho : OrderLaw) (ha : Continuous α) (hb : Continuous β)
    (hai : Function.Injective α) (hbi : Function.Injective β)
    (hab : ∀ s t, α s ≠ β t) (hap : ∀ s, α s ≠ p) (hbp : ∀ t, β t ≠ p)
    (han : ∀ s, α s ≠ 0) (hbn : ∀ t, β t ≠ 0) (hp : p.re < 0)
    (hat : Tendsto α atTop (𝓝 p)) (hbb : Tendsto β atBot (𝓝 p))
    (hab' : Tendsto α atBot (𝓝 0)) (hbt : Tendsto β atTop (𝓝 0))
    (ha' : Oriented α 1) (hb' : Oriented β 1) :
    ¬ ∃ᶠ t in atTop, (β t).im = 0 ∧ (β t).re ∈ Ioo 0 1 := by
  intro h
  refine no_recurrence ho (cont ha hb hat hbb) (inj hai hbi hab hap hbp) ?_ ?_ ?_
    zero_lt_one (oriented ha' hb' hp) ?_
  · intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [left ht]; exact han _
    · simp [weld, show p ≠ 0 by intro h'; simp [h'] at hp]
    · rw [right ht]; exact hbn _
  · have ht : Tendsto τ atTop atTop := tendsto_id.atTop_add tendsto_inv_atTop_zero.neg
    exact (hbt.comp ht).congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ h' => (right h').symm)
  · have ht : Tendsto τ atBot atBot := tendsto_id.atBot_add tendsto_inv_atBot_zero.neg
    exact (hab'.comp ht).congr' ((eventually_lt_atBot (0:ℝ)).mono fun _ h' => (left h').symm)
  · refine frequently_atTop.mpr fun a => ?_
    obtain ⟨s,hs,h'⟩ := frequently_atTop.mp h (max a 1)
    have hs' := zero_lt_one.trans_le ((le_max_right ..).trans hs)
    obtain ⟨t,ht,he⟩ := late hs'
    refine ⟨t,(le_max_left ..).trans (hs.trans ht.le),?_⟩
    rw [right (hs'.trans ht),he]
    exact h'

end Plane.Transverse.Pole
