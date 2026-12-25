import Plane.TransverseDefs

/-!
# No recurring transverse ray on a simple homoclinic loop

Cut the loop just after one crossing. A reciprocal time change
approaches the origin at time one, then starts from the opposite
end of the loop and revisits the chosen crossing at time two.
Recurrence produces arbitrarily small positive crossing coordinates
before time one. Those coordinates cannot be monotone or antitone.
-/

noncomputable section
namespace Plane.Transverse
open Filter Set Topology Metric

variable {γ : ℝ → ℂ} {T s t : ℝ}

private def u (T t : ℝ) := T + (1-t)⁻¹

private def cut (γ : ℝ → ℂ) (T t : ℝ) := if t = 1 then 0 else γ (u T t)

private theorem at_tip (ht : Tendsto γ atTop (𝓝 0)) (hb : Tendsto γ atBot (𝓝 0)) (T : ℝ) :
    ContinuousAt (cut γ T) 1 := by
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨a,ha⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht ε he)
  obtain ⟨b,hb'⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hb ε he)
  let r := |a|+|b|+|T|+1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r⁻¹,by positivity,fun t h => ?_⟩
  by_cases h1 : t = 1
  · simpa [h1] using he
  rw [cut,ite_eq_right h1,cut,ite_eq_left rfl]
  have hp : 0 < |1-t| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h1))
  have hs : r < |(1-t)⁻¹| := by
    rw [abs_inv,← inv_inv r,inv_lt_inv₀ (by positivity) hp]
    rwa [abs_sub_comm,← Real.dist_eq]
  rcases lt_or_gt_of_ne h1 with h'|h'
  · rw [abs_of_pos (inv_pos.mpr (sub_pos.mpr h'))] at hs
    apply ha
    unfold r at hs
    unfold u
    linarith [le_abs_self a,neg_le_abs T,abs_nonneg b]
  · rw [abs_of_neg (inv_lt_zero.mpr (sub_neg.mpr h'))] at hs
    apply hb'
    unfold r at hs
    unfold u
    linarith [neg_le_abs b,le_abs_self T,abs_nonneg a]

private theorem cut_continuous (hc : Continuous γ)
    (ht : Tendsto γ atTop (𝓝 0)) (hb : Tendsto γ atBot (𝓝 0)) (T : ℝ) :
    Continuous (cut γ T) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases h : t = 1
  · exact h.symm ▸ at_tip ht hb T
  have hu : ContinuousAt (u T) t := by
    unfold u
    fun_prop (disch := exact sub_ne_zero.mpr (Ne.symm h))
  exact (hc.continuousAt.comp hu).congr
    ((eventually_ne_nhds h).mono fun s hs => by simp [cut,hs])

private theorem cut_inj (hi : Function.Injective γ) (hn : ∀ t, γ t ≠ 0) (T : ℝ) :
    Function.Injective (cut γ T) := by
  intro s t h
  by_cases hs : s = 1
  · by_cases ht : t = 1
    · exact hs.trans ht.symm
    · exact (hn (u T t) (by simpa [cut,hs,ht] using h.symm)).elim
  by_cases ht : t = 1
  · exact (hn (u T s) (by simpa [cut,hs,ht] using h)).elim
  rw [cut,ite_eq_right hs,cut,ite_eq_right ht] at h
  have he := hi h
  simpa [u] using he

private theorem ordered {b : ℝ} (ho : OrderLaw) (hc : Continuous γ)
    (hi : Function.Injective γ) (hn : ∀ t, γ t ≠ 0)
    (ht : Tendsto γ atTop (𝓝 0)) (hb : Tendsto γ atBot (𝓝 0)) (hp : 0 < b)
    (hs : ∀ t, (γ t).im = 0 → (γ t).re ∈ Ioo 0 b → ∀ᶠ s in 𝓝 t,
      (s < t → (γ s).im < 0) ∧ (t < s → 0 < (γ s).im)) (T : ℝ) :
    MonotoneOn (fun t => (cut γ T t).re) (crossings (cut γ T) 0 b) ∨
    AntitoneOn (fun t => (cut γ T t).re) (crossings (cut γ T) 0 b) := by
  refine ho _ _ _ hp (cut_continuous hc ht hb T).continuousOn (cut_inj hi hn T).injOn ?_
  rintro t ⟨_,h₁,h₂⟩
  have h : t ≠ 1 := by rintro rfl; simp [cut] at h₂
  simp only [cut,ite_eq_right h] at h₁ h₂
  have hu : ContinuousAt (u T) t := by
    unfold u
    fun_prop (disch := exact sub_ne_zero.mpr (Ne.symm h))
  have hh : ∀ᶠ s in 𝓝 t, (s < 1 ∧ t < 1) ∨ (1 < s ∧ 1 < t) := by
    rcases lt_or_gt_of_ne h with h'|h'
    · exact (gt_mem_nhds h' : ∀ᶠ s in 𝓝 t, s < 1).mono fun _ hh => .inl ⟨hh,h'⟩
    · exact (lt_mem_nhds h' : ∀ᶠ s in 𝓝 t, 1 < s).mono fun _ hh => .inr ⟨hh,h'⟩
  filter_upwards [hu.eventually (hs _ h₁ h₂),hh,eventually_ne_nhds h] with s hv hst hne
  have ho' : u T s < u T t ↔ s < t := by
    unfold u
    rw [add_lt_add_iff_left]
    rcases hst with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [inv_lt_inv₀ (sub_pos.mpr ha) (sub_pos.mpr hb)]
      exact sub_lt_sub_iff_left _
    · rw [inv_lt_inv_of_neg (sub_neg.mpr ha) (sub_neg.mpr hb)]
      exact sub_lt_sub_iff_left _
  rw [cut,ite_eq_right hne]
  refine ⟨fun h' => hv.1 (ho'.mpr h'), fun h' => hv.2 ?_⟩
  refine lt_of_le_of_ne (not_lt.mp (mt ho'.mp h'.not_gt)) ?_
  intro he
  exact h'.ne (by simpa [u] using he)

theorem no_recurrence (ho : OrderLaw) (hc : Continuous γ) (hi : Function.Injective γ)
    (hn : ∀ t, γ t ≠ 0) (ht : Tendsto γ atTop (𝓝 0)) (hb : Tendsto γ atBot (𝓝 0))
    {b : ℝ} (hp : 0 < b)
    (hs : ∀ t, (γ t).im = 0 → (γ t).re ∈ Ioo 0 b → ∀ᶠ s in 𝓝 t,
      (s < t → (γ s).im < 0) ∧ (t < s → 0 < (γ s).im)) :
    ¬ ∃ᶠ t in atTop, (γ t).im = 0 ∧ (γ t).re ∈ Ioo 0 b := by
  intro hf
  obtain ⟨v,_,hv,hm⟩ := frequently_atTop.mp hf 0
  let T := v+1
  have h₂ : (2:ℝ) ∈ crossings (cut γ T) 0 b := by
    have he : cut γ T 2 = γ v := by
      rw [cut,ite_eq_right (by norm_num : (2:ℝ) ≠ 1)]
      congr 1
      unfold u T
      norm_num
    exact ⟨by norm_num,by rw [he]; exact hv,by rw [he]; exact hm⟩
  have pick (ε : ℝ) (he : 0 < ε) (d : ℝ) (hd : d < 1) :
      ∃ t ∈ crossings (cut γ T) 0 b, d < t ∧ t < 1 ∧ (cut γ T t).re < ε := by
    have hl : Tendsto (fun t => (γ t).re) atTop (𝓝 0) :=
      by simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp ht
    obtain ⟨t,⟨him,hre⟩,hsmall,hgt⟩ := (hf.and_eventually
      ((hl.eventually_lt_const he).and (eventually_gt_atTop (T+(1-max d 0)⁻¹)))).exists
    have hm' : 0 < 1-max d 0 := sub_pos.mpr (max_lt hd zero_lt_one)
    have hlarge : (1-max d 0)⁻¹ < t-T := by linarith
    have hpos := (inv_pos.mpr hm').trans hlarge
    have ha : (t-T)⁻¹ < 1-max d 0 := by
      simpa using (inv_lt_inv₀ hpos (inv_pos.mpr hm')).mpr hlarge
    let s := 1-(t-T)⁻¹
    have hleft : max d 0 < s := by unfold s; linarith
    have hright : s < 1 := sub_lt_self _ (inv_pos.mpr hpos)
    have hs' : cut γ T s = γ t := by
      rw [cut,ite_eq_right hright.ne]
      congr 1
      simp [u,s]
    refine ⟨s,⟨(le_max_right ..).trans hleft.le,?_,?_⟩,(le_max_left ..).trans_lt hleft,
      hright,?_⟩ <;> rw [hs'] <;> assumption
  rcases ordered ho hc hi hn ht hb hp hs T with h|h
  · obtain ⟨s,hs',_,hlt,_⟩ := pick 1 one_pos 0 zero_lt_one
    obtain ⟨t,ht',hst,_,he⟩ := pick _ hs'.2.2.1 s hlt
    exact he.not_ge (h hs' ht' hst.le)
  · obtain ⟨s,hs',_,hlt,he⟩ := pick _ h₂.2.2.1 0 zero_lt_one
    exact he.not_ge (h hs' h₂ (by linarith))

end Plane.Transverse
