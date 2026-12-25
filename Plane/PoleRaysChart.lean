import Plane.PoleRaysWeld

/-!
# A chart for opposite connections

The intersections with the open transverse segment are isolated
and therefore countable. Place a chart pole on the segment outside
both traces. The map z ↦ 1/(p-z) - 1/p takes infinity to a negative
real point and preserves the signs of imaginary parts. Every positive
real point in this chart comes from the original transverse segment.
-/
noncomputable section
namespace Plane.Transverse.Pole
open Filter Set Topology Complex

variable {γ α β : ℝ → ℂ} {b p : ℝ} {z : ℂ}

private theorem trace (h : Oriented γ b) :
    {r ∈ Ioo 0 b | ∃ t, γ t = r}.Countable := by
  let S := {t | (γ t).im = 0 ∧ (γ t).re ∈ Ioo 0 b}
  have hd : IsDiscrete S := by
    apply IsDiscrete.of_nhdsWithin
    rintro t ⟨him,hre⟩
    rw [le_pure_iff]
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [h _ him hre] with s hs h'
    rcases lt_trichotomy s t with hl | he | hg
    · exact ((hs.1 hl).ne h'.1).elim
    · exact he
    · exact ((hs.2 hg).ne' h'.1).elim
  have hc := (HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete hd
  apply (hc.image (fun t => (γ t).re)).mono
  rintro r ⟨hr,t,ht⟩
  exact ⟨t,by simp [S,ht,hr.1,hr.2],by simp [ht]⟩

private theorem select (ha : Oriented α b) (hb : Oriented β b) (hp : 0 < b) :
    ∃ p ∈ Ioo 0 b, (∀ t, α t ≠ p) ∧ (∀ t, β t ≠ p) := by
  obtain ⟨p,h,hp'⟩ := (((trace ha).union (trace hb)).dense_compl ℝ).exists_between hp
  exact ⟨p,hp',fun t ht => h (.inl ⟨hp',t,ht⟩),fun t ht => h (.inr ⟨hp',t,ht⟩)⟩

private def chart (p : ℝ) (z : ℂ) := ((p:ℂ)-z)⁻¹ - (p:ℂ)⁻¹

private theorem injective (p : ℝ) : Function.Injective (chart p) := by
  intro z w h
  exact sub_right_inj.mp (inv_injective (sub_left_inj.mp h))

private theorem finite (hz : z ≠ p) : chart p z ≠ -(p:ℂ)⁻¹ := by
  unfold chart
  rw [← zero_sub, ne_eq,sub_left_inj]
  exact inv_ne_zero (sub_ne_zero.mpr hz.symm)

private theorem nonzero (p : ℝ) (hz : z ≠ 0) : chart p z ≠ 0 := by
  have h : chart p 0 = 0 := by simp [chart]
  exact fun he => hz (injective p (he.trans h.symm))

private theorem continuous (hc : Continuous γ) (h : ∀ t, γ t ≠ p) :
    Continuous (fun t => chart p (γ t)) :=
  ((continuous_const.sub hc).inv₀ fun t => sub_ne_zero.mpr (h t).symm).sub continuous_const

private theorem small {l : Filter ℝ} (ht : Tendsto γ l (𝓝 0)) (hp : 0 < p) :
    Tendsto (fun t => chart p (γ t)) l (𝓝 0) := by
  have h : ContinuousAt (chart p) 0 := by
    unfold chart
    fun_prop (disch := simp [hp.ne'])
  simpa [chart,Function.comp_def] using h.tendsto.comp ht

private theorem large {l : Filter ℝ} (ht : Tendsto (fun t => ‖γ t‖) l atTop) (p : ℝ) :
    Tendsto (fun t => chart p (γ t)) l (𝓝 (-(p:ℂ)⁻¹)) := by
  have h : Tendsto (fun t => ‖(p:ℂ)-γ t‖) l atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [ht.eventually (eventually_ge_atTop (a+‖(p:ℂ)‖))] with t ht'
    rw [norm_sub_rev]
    exact le_trans (by linarith : a ≤ ‖γ t‖-‖(p:ℂ)‖) (norm_sub_norm_le _ _)
  have hv : Tendsto (fun t => ((p:ℂ)-γ t)⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp h
  simpa [chart] using hv.sub_const ((p:ℂ)⁻¹)

private theorem im (p : ℝ) (z : ℂ) : (chart p z).im = z.im / normSq ((p:ℂ)-z) := by
  simp [chart,Complex.inv_im]

private theorem axis_re (p : ℝ) (him : z.im = 0) :
    (chart p z).re = (p-z.re)⁻¹ - p⁻¹ := by
  have he : (z.re:ℂ) = z := Complex.ext rfl (by simp [him])
  unfold chart
  conv_lhs => rw [← he,← ofReal_sub,← ofReal_inv,← ofReal_inv,← ofReal_sub,ofReal_re]

private theorem preimage (hp : 0 < p) (hz : z ≠ p)
    (him : (chart p z).im = 0) (hre : 0 < (chart p z).re) :
    z.im = 0 ∧ z.re ∈ Ioo 0 p := by
  rw [im] at him
  have h := (div_eq_zero_iff.mp him).resolve_right
    (normSq_pos.mpr (sub_ne_zero.mpr hz.symm)).ne'
  rw [axis_re p h,sub_pos] at hre
  have h' := inv_pos.mp ((inv_pos.mpr hp).trans hre)
  exact ⟨h,by linarith [(inv_lt_inv₀ hp h').mp hre],sub_pos.mp h'⟩

private theorem orient (h : Oriented γ b) (hp : p ∈ Ioo 0 b) (ha : ∀ t, γ t ≠ p) :
    Oriented (fun t => chart p (γ t)) 1 := by
  intro t him hre
  obtain ⟨hi,hr,hr'⟩ := preimage hp.1 (ha _) him hre.1
  filter_upwards [h t hi ⟨hr,hr'.trans hp.2⟩] with s hs
  rw [im]
  have hn := normSq_pos.mpr (sub_ne_zero.mpr (ha s).symm)
  exact ⟨fun h' => div_neg_of_neg_of_pos (hs.1 h') hn,fun h' => div_pos (hs.2 h') hn⟩

private theorem frequent (h : ∃ᶠ t in atTop, (γ t).im = 0 ∧ 0 < (γ t).re)
    (ht : Tendsto γ atTop (𝓝 0)) (hp : 0 < p) :
    ∃ᶠ t in atTop, (chart p (γ t)).im = 0 ∧ (chart p (γ t)).re ∈ Ioo 0 1 := by
  have hr : Tendsto (fun t => (γ t).re) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp ht
  have hv : Tendsto (fun t => (chart p (γ t)).re) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using
      Complex.continuous_re.continuousAt.tendsto.comp (small ht hp)
  apply (h.and_eventually ((hr.eventually_lt_const hp).and
    (hv.eventually_lt_const zero_lt_one))).mono
  rintro t ⟨⟨hi,hre⟩,hr',hv'⟩
  refine ⟨by rw [im,hi,zero_div],?_,hv'⟩
  rw [axis_re p hi,sub_pos,inv_lt_inv₀ hp (sub_pos.mpr hr')]
  exact sub_lt_self _ hre

theorem no_recurrence_connections (ho : OrderLaw) (ha : Continuous α) (hb : Continuous β)
    (hai : Function.Injective α) (hbi : Function.Injective β)
    (hab : ∀ s t, α s ≠ β t) (han : ∀ s, α s ≠ 0) (hbn : ∀ t, β t ≠ 0)
    (hat : Tendsto (fun t => ‖α t‖) atTop atTop) (hbb : Tendsto (fun t => ‖β t‖) atBot atTop)
    (hab' : Tendsto α atBot (𝓝 0)) (hbt : Tendsto β atTop (𝓝 0))
    (hp : 0 < b) (ha' : Oriented α b) (hb' : Oriented β b) :
    ¬ ∃ᶠ t in atTop, (β t).im = 0 ∧ 0 < (β t).re := by
  obtain ⟨p,hp',hap,hbp⟩ := select ha' hb' hp
  have hneg : (-(p:ℂ)⁻¹).re < 0 := by
    rw [← ofReal_inv,← ofReal_neg,ofReal_re]
    exact neg_neg_of_pos (inv_pos.mpr hp'.1)
  intro h
  exact no_recurrence_pair ho (continuous ha hap) (continuous hb hbp)
    ((injective p).comp hai) ((injective p).comp hbi)
    (fun s t he => hab _ _ (injective p he)) (fun t => finite (hap t)) (fun t => finite (hbp t))
    (fun t => nonzero _ (han t)) (fun t => nonzero _ (hbn t)) hneg
    (large hat p) (large hbb p) (small hab' hp'.1) (small hbt hp'.1)
    (orient ha' hp' hap) (orient hb' hp' hbp) (frequent h hbt hp'.1)

end Plane.Transverse.Pole
