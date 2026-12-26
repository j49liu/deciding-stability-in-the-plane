import Plane.FlowDerivative
import Plane.FlowLocal
import Plane.LoopRaysSign

/-! # Inward motion on a locally invariant punctured arm -/

noncomputable section
namespace Plane.Sector
open Evolution Filter Set Metric Topology

variable {b d : Evolution ℂ} {B : ℂ → ℂ} {K : Set ℂ} {R : ℝ} {x : ℂ}

private theorem smaller (hb : b.Solves B) (hi : inner ℝ x (B x) < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ‖b.run x t‖ < ‖x‖ := by
  have h := (hb x 0 le_rfl (b.initial x)).norm_sq.const_sub (‖x‖ ^ 2)
  rw [b.start] at h
  have hh := Transverse.transverse h (by simp [b.start])
    (neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) hi))
  filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with t ht he
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_pos.mp (he.2 ht))

/-- Closure is needed only in the punctured disk. An arm may omit
the origin and its far endpoint. -/
theorem slide_stays (hw : b.ForwardComplete) (hb : b.Solves B) (hr : b.Reverses d)
    (hc : ∀ z ∈ closure K, z ≠ 0 → ‖z‖ < R → z ∈ K)
    (hl : ∀ z ∈ K, z ≠ 0 → ‖z‖ < R → ∀ᶠ t in 𝓝[>] (0:ℝ), b.run z t ∈ K)
    (hi : ∀ z ∈ K, z ≠ 0 → ‖z‖ < R → inner ℝ z (B z) < 0)
    (hk : x ∈ K) (hx : x ≠ 0) (hR : ‖x‖ < R) :
    ∀ t, 0 ≤ t → b.run x t ∈ K ∧ ‖b.run x t‖ ≤ ‖x‖ := by
  let D := closure K ∩ closedBall 0 ‖x‖
  have hmem {t : ℝ} (ht : 0 ≤ t) (hz : b.run x t ∈ D) :
      b.run x t ∈ K ∧ ‖b.run x t‖ ≤ ‖x‖ := by
    have hn := mem_closedBall_zero_iff.mp hz.2
    exact ⟨hc _ hz.1 (hr.nonzero hx ht (hw x t ht)) (hn.trans_lt hR),hn⟩
  intro T hT
  have hs : IsClosed (b.run x ⁻¹' D ∩ Icc 0 T) := by
    rw [inter_comm]
    exact (continuous_run (hw x T hT)).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_closure.inter isClosed_closedBall)
  have h0 : 0 ∈ b.run x ⁻¹' D := by
    rw [mem_preimage,b.start]
    exact ⟨subset_closure hk,mem_closedBall_zero_iff.mpr le_rfl⟩
  apply hmem hT
  apply hs.mem_of_ge_of_forall_exists_gt h0 hT
  rintro t ⟨hz,ht,ht'⟩
  obtain ⟨h₁,h₂⟩ := hmem ht hz
  have hn := hr.nonzero hx ht (hw x t ht)
  have hl' := hl _ h₁ hn (h₂.trans_lt hR)
  have hi' := smaller hb (hi _ h₁ hn (h₂.trans_lt hR))
  obtain ⟨u,hu,hk',hu'⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 (T-t)
    from Ioo_mem_nhdsGT (sub_pos.mpr ht')).and (hl'.and hi')).exists
  refine ⟨t+u,?_,lt_add_of_pos_right _ hu.1,by linarith [hu.2]⟩
  rw [mem_preimage,b.evolve _ _ _ ht hu.1.le (hw _ _ (add_nonneg ht hu.1.le))]
  exact ⟨subset_closure hk',mem_closedBall_zero_iff.mpr (hu'.le.trans h₂)⟩

theorem slide_decreases (hw : b.ForwardComplete) (hb : b.Solves B) (hr : b.Reverses d)
    (hi : ∀ z ∈ K, z ≠ 0 → ‖z‖ < R → inner ℝ z (B z) < 0)
    (hx : x ≠ 0) (hR : ‖x‖ < R)
    (hs : ∀ t, 0 ≤ t → b.run x t ∈ K ∧ ‖b.run x t‖ ≤ ‖x‖) :
    StrictAntiOn (fun t => ‖b.run x t‖) (Ici 0) := by
  have hd (t : ℝ) (ht : t ∈ Ici (0:ℝ)) := (hb x t ht (hw _ _ ht)).norm_sq
  have ha : StrictAntiOn (fun t => ‖b.run x t‖^2) (Ici 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    exact mul_neg_of_pos_of_neg (by norm_num) (hi _ (hs _ ht').1
      (hr.nonzero hx ht' (hw _ _ ht')) ((hs _ ht').2.trans_lt hR))
  exact fun _ ht _ hu h => (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ha ht hu h)

/-- A nonzero accumulation point would move to a smaller radius, also
accumulated by the orbit. This contradicts monotonicity of its radius. -/
theorem slide_local (hw : b.ForwardComplete) (hb : b.Solves B) (hr : b.Reverses d)
    (hc : ∀ z ∈ closure K, z ≠ 0 → ‖z‖ < R → z ∈ K)
    (hl : ∀ z ∈ K, z ≠ 0 → ‖z‖ < R → ∀ᶠ t in 𝓝[>] (0:ℝ), b.run z t ∈ K)
    (hi : ∀ z ∈ K, z ≠ 0 → ‖z‖ < R → inner ℝ z (B z) < 0)
    (hk : x ∈ K) (hx : x ≠ 0) (hR : ‖x‖ < R) :
    b.Attracted x ∧ ∀ t, 0 ≤ t → b.run x t ∈ K ∧ ‖b.run x t‖ ≤ ‖x‖ := by
  have hs := slide_stays hw hb hr hc hl hi hk hx hR
  have ht : b.Trapped x ‖x‖ := fun _ h => ⟨hw _ _ h,(hs _ h).2⟩
  refine ⟨?_,hs⟩
  rcases hw.pole_or_cluster x with (ha|he)|⟨y,hy,ha⟩
  · exact ha
  · exact (ht.no_escape he).elim
  have hcl : y ∈ closure K := by
    by_contra hn
    have hu := ha.frequently (isClosed_closure.isOpen_compl.mem_nhds hn)
    obtain ⟨t,ht',hu'⟩ := frequently_atTop.mp hu 0
    exact hu' (subset_closure (hs t ht').1)
  have hy' := (ht.bound_cluster ha).trans_lt hR
  have hsm := smaller hb (hi y (hc y hcl hy hy') hy hy')
  obtain ⟨u,hu,hu'⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from
    self_mem_nhdsWithin).and hsm).exists
  have hlow : ∃ᶠ t in atTop, ‖b.run x t‖ < ‖y‖ :=
    (hw.cluster_forward ha hu.le).frequently ((isOpen_lt continuous_norm continuous_const).mem_nhds hu')
  obtain ⟨t,ht₀,ht'⟩ := frequently_atTop.mp hlow 0
  have hhigh : ∃ᶠ v in atTop, ‖b.run x t‖ < ‖b.run x v‖ :=
    ha.frequently ((isOpen_lt continuous_const continuous_norm).mem_nhds ht')
  obtain ⟨v,hv,hv'⟩ := frequently_atTop.mp hhigh t
  exact (hv'.not_ge ((slide_decreases hw hb hr hi hx hR hs).antitoneOn
    ht₀ (ht₀.trans hv) hv)).elim


theorem slide (hw : b.ForwardComplete) (hb : b.Solves B) (hr : b.Reverses d)
    (hc : IsClosed K)
    (hl : ∀ z ∈ K, z ≠ 0 → ‖z‖ < R → ∀ᶠ t in 𝓝[>] (0:ℝ), b.run z t ∈ K)
    (hi : ∀ z ∈ K, z ≠ 0 → ‖z‖ < R → inner ℝ z (B z) < 0)
    (hk : x ∈ K) (hx : x ≠ 0) (hR : ‖x‖ < R) :
    b.Attracted x ∧ ∀ t, 0 ≤ t → b.run x t ∈ K ∧ ‖b.run x t‖ ≤ ‖x‖ :=
  slide_local hw hb hr (fun _ hz _ _ => hc.closure_eq ▸ hz) hl hi hk hx hR

/-- On any attracted nonstationary orbit the radial velocity is
strictly negative at arbitrarily late times. -/
theorem inward_frequently (hb : b.Solves B) (hr : b.Reverses d)
    (hx : x ≠ 0) (ha : b.Attracted x) :
    ∃ᶠ t in atTop, inner ℝ (b.run x t) (B (b.run x t)) < 0 := by
  apply frequently_atTop.mpr
  intro T
  let a := max T 0
  have ha₀ : 0 ≤ a := le_max_right _ _
  have hpos := norm_pos_iff.mpr (hr.nonzero hx ha₀ (ha.1 _ ha₀))
  obtain ⟨v,hv,hv'⟩ := ((eventually_gt_atTop a).and
    ((tendsto_zero_iff_norm_tendsto_zero.mp ha.2).eventually_lt_const hpos)).exists
  have hd (t : ℝ) (ht : 0 ≤ t) := (hb x t ht (ha.1 t ht)).norm_sq
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope
    (fun u => ‖b.run x u‖ ^ 2) (fun u => 2 * inner ℝ (b.run x u) (B (b.run x u))) hv
    (fun u hu => (hd u (ha₀.trans hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => hd u (ha₀.trans hu.1.le))
  refine ⟨t,(le_max_left T 0).trans ht.1.le,?_⟩
  have hn : (‖b.run x v‖ ^ 2 - ‖b.run x a‖ ^ 2) / (v - a) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv'))
      (sub_pos.mpr hv)
  exact neg_of_mul_neg_right (he.trans_lt hn) (by norm_num)

theorem inward_near (hb : b.Solves B) (hr : b.Reverses d)
    (hx : x ≠ 0) (ha : b.Attracted x) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ t > T, 0 < t ∧ b.run x t ≠ 0 ∧ ‖b.run x t‖ < ε ∧
      inner ℝ (b.run x t) (B (b.run x t)) < 0 := by
  have hsmall := (tendsto_zero_iff_norm_tendsto_zero.mp ha.2).eventually_lt_const hε
  obtain ⟨t,hi,ht,ht₀,hs⟩ := ((inward_frequently hb hr hx ha).and_eventually
    ((eventually_gt_atTop T).and ((eventually_gt_atTop 0).and hsmall))).exists
  exact ⟨t,ht,ht₀,hr.nonzero hx ht₀.le (ha.1 _ ht₀.le),hs,hi⟩

end Plane.Sector
