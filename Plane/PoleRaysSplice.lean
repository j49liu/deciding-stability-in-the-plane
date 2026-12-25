import Plane.LoopRaysAnalytic

/-! # Complete orbits and the circuit at the pole at infinity -/
noncomputable section
namespace Plane.Transverse.Pole
open Plane.Evolution Filter Set Topology

variable {f b : Evolution ℂ} {x : ℂ}

theorem nonzero (hr : Reverses f b) (hx : x ≠ 0)
    (hf : f.ForwardComplete) (hb : b.ForwardComplete) (t : ℝ) : splice f b x t ≠ 0 := by
  unfold splice
  split
  · rename_i h
    exact hr.symm.nonzero hx h (hb x _ h)
  · rename_i h
    have h' : 0 ≤ -t := by linarith
    exact hr.nonzero hx h' (hf x _ h')

theorem shift (hr : Reverses f b) (hc : b.ForwardComplete) (hf : f.ForwardComplete)
    (t s : ℝ) (hs : 0 ≤ s) : b.run (splice f b x t) s = splice f b x (t+s) := by
  by_cases ht : 0 ≤ t
  · rw [splice,ite_eq_left ht,splice,ite_eq_left (add_nonneg ht hs)]
    exact (b.evolve _ _ _ ht hs (hc _ _ (add_nonneg ht hs))).symm
  rw [splice,ite_eq_right ht]
  have h₀ : 0 ≤ -t := by linarith
  by_cases hu : 0 ≤ t+s
  · have he := b.evolve (f.run x (-t)) (-t) (t+s) h₀ hu (hc _ _ (add_nonneg h₀ hu))
    rw [show -t+(t+s) = s by ring,(hr.forward _ _ h₀ (hf x _ h₀)).2] at he
    rwa [splice,ite_eq_left hu]
  · rw [splice,ite_eq_right hu,hr.backward_from (hf x _ h₀) ⟨hs,by linarith⟩]
    congr 1
    ring

theorem velocity {G : ℂ → ℂ} (hr : Reverses f b) (hc : b.ForwardComplete)
    (hf : f.ForwardComplete) (hg : b.Solves G) (t : ℝ) :
    HasDerivAt (splice f b x) (G (splice f b x t)) t := by
  let a := t-1
  have h : 0 < t-a := by unfold a; linarith
  have hd := hg (splice f b x a) (t-a) h.le (hc _ _ h.le)
  have he := hd.scomp t ((hasDerivAt_id' t).sub_const a)
  rw [one_smul,shift (x := x) hr hc hf _ _ h.le,add_sub_cancel] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show a < t by linarith)] with s hs
  rw [Function.comp_apply,shift (x := x) hr hc hf _ _ (by exact sub_nonneg.mpr (le_of_lt hs)),
    add_sub_cancel]


theorem escape_top (f : Evolution ℂ) (hb : b.Escapes x) :
    Tendsto (fun t => ‖splice f b x t‖) atTop atTop :=
  hb.2.congr' ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => by simp [splice,ht])

theorem escape_bot (b : Evolution ℂ) (hf : f.Escapes x) :
    Tendsto (fun t => ‖splice f b x t‖) atBot atTop :=
  (hf.2.comp tendsto_neg_atBot_atTop).congr'
    ((eventually_lt_atBot (0:ℝ)).mono fun _ ht => by simp [splice,ht.not_ge])

theorem shifted_attraction (hr : Reverses f b) (hf : f.ForwardComplete)
    (hb : b.ForwardComplete) (ha : b.Attracted x) (s : ℝ) :
    b.Attracted (splice f b x s) := by
  have ht : Tendsto (fun u : ℝ => s+u) atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  exact ⟨hb _, ((splice_top f ha).comp ht).congr' ((eventually_ge_atTop (0:ℝ)).mono
    fun u hu => (shift hr hb hf s u hu).symm)⟩

theorem shifted_escape (hr : Reverses f b) (hf : f.ForwardComplete)
    (hb : b.ForwardComplete) (he : b.Escapes x) (s : ℝ) :
    b.Escapes (splice f b x s) := by
  have ht : Tendsto (fun u : ℝ => s+u) atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  exact ⟨hb _, ((escape_top f he).comp ht).congr' ((eventually_ge_atTop (0:ℝ)).mono
    fun u hu => congrArg norm (shift hr hb hf s u hu).symm)⟩

theorem injective (hr : Reverses f b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hx : x ≠ 0) (he : b.ReachesPole x) : Function.Injective (splice f b x) := by
  have hne (s t : ℝ) (hst : s < t) : splice f b x s ≠ splice f b x t := by
    intro h
    have hp : b.Returns (splice f b x s) :=
      ⟨t-s,sub_pos.mpr hst,hb _ _ (sub_nonneg.mpr hst.le),
        by rw [shift hr hb hf _ _ (sub_nonneg.mpr hst.le),add_sub_cancel,h]⟩
    rcases he with ha | he
    · exact hp.not_attracted (nonzero hr hx hf hb s) (shifted_attraction hr hf hb ha s)
    let R := ‖splice f b x s‖ + 1
    have hR : ‖splice f b x s‖ < R := lt_add_one _
    have hfreq : ∃ᶠ u in atTop, ‖b.run (splice f b x s) u‖ < R :=
      hp.cluster.frequently ((isOpen_lt continuous_norm continuous_const).mem_nhds hR)
    obtain ⟨u,hu,hu'⟩ := (hfreq.and_eventually ((shifted_escape hr hf hb he s).large R)).exists
    exact hu.not_ge hu'.le
  intro s t h
  exact le_antisymm (le_of_not_gt fun h' => hne _ _ h' h.symm)
    (le_of_not_gt fun h' => hne _ _ h' h)

theorem disjoint {y : ℂ} (hr : Reverses f b) (hf : f.ForwardComplete)
    (hb : b.ForwardComplete) (he : b.Escapes x) (ha : b.Attracted y) (s t : ℝ) :
    splice f b x s ≠ splice f b y t := by
  intro h
  have h' := shifted_escape hr hf hb he s
  rw [h] at h'
  obtain ⟨u,hu,hu'⟩ := ((h'.large 1).and
    ((shifted_attraction hr hf hb ha t).small zero_lt_one)).exists
  exact hu.not_ge hu'.le

theorem infinity_ray {F : ℂ → ℂ} (ho : OrderLaw) (ha : AnalyticAt ℝ (invField (-F)) 0)
    (hr : Reverses f b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hd : f.Solves F) (hx : x ≠ 0) (he : f.Escapes x) (he' : b.Escapes x) :
    RayTest (f.Directions x) := by
  let γ := splice b f x
  let δ := fun t => invPoint (γ t)
  have hn (t : ℝ) : γ t ≠ 0 := nonzero hr.symm hx hb hf t
  have hi : Function.Injective δ := by
    intro s t h
    exact injective hr.symm hb hf hx (.inr he) (by simpa [δ,γ] using congrArg invPoint h)
  have hn' (t : ℝ) : δ t ≠ 0 := mt invPoint_zero_iff.mp (hn t)
  have ht : Tendsto δ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [δ,γ,invPoint_norm,Function.comp_def] using
      tendsto_inv_atTop_zero.comp (escape_top b he)
  have hb' : Tendsto δ atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [δ,γ,invPoint_norm,Function.comp_def] using
      tendsto_inv_atTop_zero.comp (escape_bot f he')
  have hd' (t : ℝ) : HasDerivAt δ (invField (-F) (δ t)) t := by
    apply invPoint_hasDerivAt (X := -F) _ (hn t)
    simpa [γ] using velocity (x := x) hr.symm hf hb hd t
  have hsame (t : ℝ) (ht' : 0 ≤ t) : ‖δ t‖⁻¹ • δ t = f.Directions x t := by
    have hh : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.mpr (hn t)
    rw [show δ t = invPoint (γ t) from rfl,invPoint_norm,inv_inv,invPoint_def,smul_smul,
      show ‖γ t‖ * (‖γ t‖ ^ 2)⁻¹ = ‖γ t‖⁻¹ by field_simp]
    simp [γ,splice,ht',Directions]
  intro w hw
  have h := analytic_ray ho ha hi hn' ht hb' hd' w
    ((hw.and_eventually (eventually_ge_atTop (0:ℝ))).mono fun t hh =>
      (hsame t hh.2).trans hh.1)
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t ht' hu
  exact (hsame t hu).symm.trans ht'

end Plane.Transverse.Pole
