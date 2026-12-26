import Mathlib

/-! # Strict order of exit heights on a variable clock

For a passage of length L, write s = L (1 − t). The two trajectories
then satisfy a common equation on the overlap of their s-intervals.
Uniqueness at an intersection would give equal heights at the start of
the shorter passage, where the longer one is already strictly lower.
-/

noncomputable section
namespace Plane.Foliate.Circuit
open Set Filter Topology

/-- The neighbourhood may depend on the individual point of the solution. -/
def ClockRegular (V : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  ∃ K, ∃ U ∈ 𝓝 p, LipschitzOnWith K V U

variable {V : ℝ × ℝ → ℝ} {b L M : ℝ} {x y p : ℝ → ℝ}

theorem ClockRegular.of_analytic {w : ℝ × ℝ} (h : AnalyticAt ℝ V w) :
    ClockRegular V w := h.hasStrictFDerivAt.exists_lipschitzOnWith

private def Solves (V : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (L : ℝ) :=
  ∀ s ∈ Icc 0 L, HasDerivAt x (-V (s,x s)) s ∧ ClockRegular V (s,x s)

private theorem Solves.continuous (h : Solves V x L) : ContinuousOn x (Icc 0 L) :=
  fun s hs => (h s hs).1.continuousAt.continuousWithinAt

private theorem ordered (hx : Solves V x L) (hy : Solves V y L) (hL : 0 ≤ L)
    (hl : y L < x L) : y 0 < x 0 := by
  by_contra! h
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hL (hx.continuous.sub hy.continuous)
    (show (0:ℝ) ∈ Icc (x 0 - y 0) (x L - y L) from ⟨sub_nonpos.mpr h,sub_nonneg.mpr hl.le⟩)
  let S := (fun s => (s,x s)) '' Icc 0 L ∪ (fun s => (s,y s)) '' Icc 0 L
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk hx.continuous)).union (isCompact_Icc.image_of_continuousOn
      (continuousOn_id.prodMk hy.continuous))
  have hr (v) (hv : v ∈ S) : ClockRegular V v := by
    rcases hv with ⟨s,hs,rfl⟩|⟨s,hs,rfl⟩
    · exact (hx s hs).2
    exact (hy s hs).2
  have hloc : LocallyLipschitzOn S V := by
    intro v hv
    obtain ⟨K,U,hU,hK⟩ := hr v hv
    exact ⟨K,U,nhdsWithin_le_nhds hU,hK⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS hloc
  let R (s : ℝ) := {z : ℝ | (s,z) ∈ S}
  have hV (s : ℝ) : LipschitzOnWith K (fun z => -V (s,z)) (R s) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [dist_neg_neg]
    simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using
      hK.dist_le_mul (s,u) hu (s,v) hv
  have hs : Icc a L ⊆ Icc 0 L := Icc_subset_Icc ha.1 le_rfl
  have ht {s : ℝ} (h : s ∈ Ico a L) : s ∈ Icc 0 L := hs (Ico_subset_Icc_self h)
  have hu := ODE_solution_unique_of_mem_Icc_right (s := R) (v := fun s z => -V (s,z))
    (fun s _ => hV s) (hx.continuous.mono hs) (fun s h => (hx s (ht h)).1.hasDerivWithinAt)
    (fun s h => Or.inl ⟨s,ht h,rfl⟩) (hy.continuous.mono hs)
    (fun s h => (hy s (ht h)).1.hasDerivWithinAt) (fun s h => Or.inr ⟨s,ht h,rfl⟩)
    (sub_eq_zero.mp he)
  exact hl.ne' (hu (right_mem_Icc.mpr ha.2))

private theorem reparametrize (hM : 0 < M) (h : L ≤ M)
    (hy : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt y (M * V (M*(1-t),y t)) t ∧
      ClockRegular V (M*(1-t),y t)) :
    Solves V (fun s => y (1-s/M)) L := by
  intro s hs
  have ht : 1-s/M ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hM).mpr (hs.2.trans h)),
      sub_le_self _ (div_nonneg hs.1 hM.le)⟩
  have ht' := hy _ ht
  rw [show M*(1-(1-s/M)) = s by field_simp; ring] at ht'
  refine ⟨?_,ht'.2⟩
  convert! ht'.1.comp s (((hasDerivAt_id' s).div_const M).const_sub 1) using 1
  field_simp

/-- Only the heights along the selected solutions need be regular. -/
theorem endpoint_strictAnti (h : ∀ L : ℝ, 0 < L → ∃ y : ℝ → ℝ,
    y 0 = b ∧ y 1 = p L ∧ (∀ t ∈ Ioc (0:ℝ) 1, y t < b) ∧
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt y (L * V (L*(1-t),y t)) t ∧
      ClockRegular V (L*(1-t),y t)) :
    StrictAntiOn p (Ioi 0) := by
  intro L hL M hM hLM
  have hl : 0 < L := hL
  have hm : 0 < M := hM
  obtain ⟨x,hx₀,hx₁,_,hx⟩ := h L hl
  obtain ⟨y,_,hy₁,hb,hy⟩ := h M hm
  have ht : 1-L/M ∈ Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hm).mpr hLM),sub_le_self _ (div_nonneg hl.le hm.le)⟩
  have hh : y (1-L/M) < x (1-L/L) := by
    rw [div_self hl.ne',sub_self,hx₀]
    exact hb _ ht
  simpa only [zero_div,sub_zero,hx₁,hy₁] using
    ordered (reparametrize hl le_rfl hx) (reparametrize hm hLM.le hy) hl.le hh

end Plane.Foliate.Circuit
