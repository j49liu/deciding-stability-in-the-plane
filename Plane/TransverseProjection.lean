import Plane.TransverseChart

/-! # Projection to a transverse segment

The projection time is bounded by twice the absolute normal coordinate.
Any such choice varies continuously at the points of the segment.
-/

noncomputable section
namespace Plane.Transverse.Chart
open Set Filter Metric Topology Evolution

variable {F : ℂ → ℂ} {z x : ℂ} {f b : Evolution ℂ} (C : Chart F z)

def duration (y : ℂ) := 2 * |C.H y|

lemma duration_nonneg (y : ℂ) : 0 ≤ C.duration y := by unfold duration; positivity

lemma duration_limit (hx : x ∈ C.carrier) : Tendsto C.duration (𝓝 x) (𝓝 0) := by
  have hc : Continuous C.duration := continuous_const.mul C.contH.abs
  have he : C.duration x = 0 := by simp [duration,H,hx.1]
  exact he ▸ hc.tendsto x

lemma nearby (hx : x ∈ C.carrier) {V : Set ℂ} (hv : V ∈ 𝓝 x) (f : Evolution ℂ) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 (C.duration y), f.run y t ∈ V := by
  have hc : ContinuousAt (fun p : ℂ × ℝ => f.run p.1 p.2) (x,0) :=
    f.continuous.continuousAt (f.domain.mem_nhds (f.initial x))
  have hv' : V ∈ 𝓝 (f.run x 0) := by rwa [f.start]
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (eventually_mem_set.mpr hv'))
  filter_upwards [ball_mem_nhds x hδ,(C.duration_limit hx).eventually (gt_mem_nhds hδ)]
    with y hy hy' t ht
  apply hs (y := (y,t))
  rw [Prod.dist_eq]
  exact max_lt hy (by simpa [abs_of_nonneg ht.1] using ht.2.trans_lt hy')

lemma gain (hf : f.ForwardComplete) (hd : f.Solves F) {y : ℂ} {T : ℝ} (ht : 0 ≤ T)
    (h : ∀ t ∈ Icc 0 T, 1/2 < C.speed (f.run y t)) :
    C.H y + T/2 ≤ C.H (f.run y T) := by
  rcases ht.eq_or_lt with rfl|hp
  · simp [f.start]
  have hh := C.contH.comp_continuousOn (continuous_run (hf y T ht))
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (C.H ∘ f.run y)
    (fun t => C.speed (f.run y t)) hp hh
    (fun t ht => C.derivative _ _ (hd y t ht.1.le (hf y t ht.1.le)))
  simp only [Function.comp_apply,f.start,sub_zero] at he
  linarith [(lt_div_iff₀ hp).mp ((h s (Ioo_subset_Icc_self hs)).trans_eq he)]

def Projects (f b : Evolution ℂ) (y p : ℂ) : Prop :=
  p ∈ C.carrier ∧ ∃ t ∈ Icc 0 (C.duration y), t ≤ 1 ∧ (f.run y t = p ∨ b.run y t = p)

def tube (f b : Evolution ℂ) := {y | ∃ p, C.Projects f b y p}

theorem neighborhood (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hr : f.Reverses b) (hd : f.Solves F) (hx : x ∈ C.carrier) :
    C.tube f b ∈ 𝓝 x := by
  let V := {y | C.X y ∈ Ioo C.a C.b ∧ 1/2 < C.speed y}
  have hv : V ∈ 𝓝 x :=
    inter_mem (C.contX.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx.2))
      (C.normal.continuousAt.preimage_mem_nhds (lt_mem_nhds (C.bound _ hx.1 hx.2)))
  filter_upwards [C.nearby hx hv f,C.nearby hx hv b,
    (C.duration_limit hx).eventually (gt_mem_nhds one_pos)] with y hu hw hy
  let T := C.duration y
  have ht : 0 ≤ T := C.duration_nonneg y
  rcases le_total (C.H y) 0 with hn|hp
  · have he := C.gain hf hd (y := y) ht (fun t h => (hu t h).2)
    have hu' : 0 ≤ C.H (f.run y T) := by
      have he' : T = 2*(-C.H y) := by simp [T,duration,abs_of_nonpos hn]
      linarith
    have hc := C.contH.comp_continuousOn (continuous_run (hf y T ht))
    obtain ⟨t,hs,heq⟩ := intermediate_value_Icc ht hc (show (0:ℝ) ∈ _ from
      ⟨by simpa [f.start] using hn,hu'⟩)
    exact ⟨_,⟨heq,(hu t hs).1⟩,t,hs,hs.2.trans hy.le,.inl rfl⟩
  · have he := C.gain hf hd (y := b.run y T) ht (fun t h => by
      rw [hr.symm.backward_from (hb y T ht) h]
      exact (hw _ ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩).2)
    rw [(hr.backward y T ht (hb y T ht)).2] at he
    have hw' : C.H (b.run y T) ≤ 0 := by
      have he' : T = 2*C.H y := by simp [T,duration,abs_of_nonneg hp]
      linarith
    have hc := C.contH.comp_continuousOn (continuous_run (hb y T ht))
    obtain ⟨t,hs,heq⟩ := intermediate_value_Icc' ht hc (show (0:ℝ) ∈ _ from
      ⟨hw',by simpa [b.start] using hp⟩)
    exact ⟨_,⟨heq,(hw t hs).1⟩,t,hs,hs.2.trans hy.le,.inr rfl⟩

def projection (f b : Evolution ℂ) (y : ℂ) : ℂ := by
  classical
  exact if h : ∃ p, C.Projects f b y p then h.choose else y

lemma projects {y : ℂ} (hy : y ∈ C.tube f b) :
    C.Projects f b y (C.projection f b y) := by
  change ∃ p, C.Projects f b y p at hy
  rw [projection,dite_eq_left hy]
  exact hy.choose_spec

lemma fixed (f b : Evolution ℂ) (hx : x ∈ C.carrier) :
    C.projection f b x = x := by
  have ht : C.duration x = 0 := by simp [duration,H,hx.1]
  have hs : x ∈ C.tube f b :=
    ⟨x,hx,0,⟨le_rfl,ht.ge⟩,zero_le_one,.inl (f.start x)⟩
  obtain ⟨_,t,ht',_,he⟩ := C.projects hs
  have : t = 0 := le_antisymm (ht'.2.trans_eq ht) ht'.1
  simpa [this,f.start,b.start,eq_comm] using he

lemma proj_cont (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hr : f.Reverses b) (hd : f.Solves F) (hx : x ∈ C.carrier) :
    ContinuousAt (C.projection f b) x := by
  rw [ContinuousAt,C.fixed _ _ hx]
  apply tendsto_def.mpr
  intro V hv
  filter_upwards [C.nearby hx hv f,C.nearby hx hv b,C.neighborhood hf hb hr hd hx]
    with y hu hw hy
  change C.projection f b y ∈ V
  obtain ⟨_,t,ht,_,he|he⟩ := C.projects hy
  · exact he ▸ hu t ht
  · exact he ▸ hw t ht

end Plane.Transverse.Chart
