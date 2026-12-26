import Plane.MonodromyTrapped
import Plane.ScoreDecay

/-! # A fixed transverse rational ray for monodromic analytic germs -/

namespace Plane.Monodromy
open Plane.Evolution Plane.Slit Set Filter Topology

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {a R : ℝ}

private theorem approach {u v : ℝ → ℝ} (hc : Continuous v)
    (hd : ∀ t, 0 ≤ t → HasDerivAt u (v (u t)) t)
    (hu : ∀ t, 0 ≤ t → u t ∈ Ioo 0 a)
    (hn : ∀ r ∈ Ioo 0 a, v r < 0) : Tendsto u atTop (𝓝 0) := by
  have ha := Escape.anti_ray (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => (hn _ (hu t ht)).le)
  obtain ⟨L,hL,ht,hle⟩ := Escape.anti_limit ha (fun t ht => (hu t ht).1.le)
  rcases hL.eq_or_lt with h|h
  · rwa [h]
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (hle 0 le_rfl)) hc.continuousOn
  have hv := hn r ⟨h.trans_le hr.1,hr.2.trans_lt (hu 0 le_rfl).2⟩
  have he (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (fun s => u s - v r*s)
      (v (u t) - v r) (Ici 0) t := by
    simpa [Pi.sub_def] using ((hd t ht).sub ((hasDerivAt_id' t).const_mul (v r))).hasDerivWithinAt
  have ham := Escape.anti_ray he (fun t ht =>
    sub_nonpos.mpr (hm ⟨hle t ht,ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht⟩))
  obtain ⟨T,hT⟩ := exists_gt (max 0 (u 0 / - v r))
  rw [max_lt_iff] at hT
  have hii := ham (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT.1.le) hT.1.le
  linarith [(div_lt_iff₀ (neg_pos.mpr hv)).mp hT.2,(hu T hT.1.le).1]

private theorem normal_bound {g : ℂ → ℝ}
    (hg : AnalyticAt ℝ g 0) (hz : ∀ᶠ r : ℝ in 𝓝 0, g r = 0) :
    ∃ K R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖z‖ < R → ‖g z‖ ≤ K * ‖z.im‖ := by
  obtain ⟨K,S,hs,hK⟩ := (hg.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hr : Tendsto Complex.re (𝓝 (0:ℂ)) (𝓝 0) := Complex.continuous_re.continuousAt
  have hr' : Tendsto (fun z : ℂ => (z.re:ℂ)) (𝓝 0) (𝓝 0) :=
    by simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hbound : ∀ᶠ z : ℂ in 𝓝 0, ‖g z‖ ≤ (K:ℝ) * ‖z.im‖ := by
    filter_upwards [hr.eventually hz,hr'.eventually_mem hs,hs] with z hz' h₁ h₂
    have he : z - z.re = (z.im:ℂ)*Complex.I := by
      linear_combination -(Complex.re_add_im z)
    have hh := lipschitzOnWith_iff_norm_sub_le.mp hK h₂ h₁
    rw [hz',sub_zero,he,norm_mul,Complex.norm_real,Complex.norm_I,mul_one] at hh
    exact hh
  obtain ⟨R,hR,hR'⟩ := Metric.eventually_nhds_iff.mp hbound
  exact ⟨K,R,hR,fun z hz => hR' (by simpa using hz)⟩

private theorem forbidden (hr : f.Reverses b) (hd : f.Solves F) (hc : Continuous F)
    (ha : AnalyticAt ℝ F 0) (hnd : NoDirection f)
    (hz : ∀ᶠ r : ℝ in 𝓝 0, (F r).im = 0)
    (ha' : 0 < a) (hn : ∀ r ∈ Ioo 0 a, (F r).re < 0) : False := by
  obtain ⟨K,B,hB,hK⟩ := normal_bound (g := fun z => (F z).im)
    ((Complex.imCLM.analyticAt _).comp ha) hz
  obtain ⟨R,hR,hm⟩ := exists_between (lt_min hB ha')
  obtain ⟨r,hr₀,hrR⟩ := exists_between hR
  have hx := Complex.ofReal_ne_zero.mpr hr₀.ne'
  have hxr : ‖(r:ℂ)‖ < R := by simpa [Real.norm_of_nonneg hr₀.le] using hrR
  let γ := f.run ↑r
  let u (t : ℝ) := (γ t).re
  have hu0 : u 0 = r := by simp [u,γ,f.start]
  have hdu (t : ℝ) (ht : 0 ≤ t) (hl : f.live ↑r t) :
      HasDerivAt u (F (γ t)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd _ _ ht hl)
  have axis (s : ℝ) (hs : 0 ≤ s) (hl : f.live ↑r s)
      (hb : ∀ t ∈ Icc 0 s, ‖γ t‖ ≤ R) :
      γ s = (u s:ℂ) ∧ 0 < u s ∧ ‖γ s‖ ≤ r := by
    have hI (t : ℝ) (ht : t ∈ Icc 0 s) : (γ t).im = 0 :=
      eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (Complex.continuous_im.comp_continuousOn (continuous_run hl))
        (fun v hv => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt v
          (hd _ _ hv.1 (live_mono hl ⟨hv.1,hv.2.le⟩))).hasDerivWithinAt)
        (by simp [f.start])
        (fun v hv => hK _ ((hb v ⟨hv.1,hv.2.le⟩).trans_lt (lt_min_iff.mp hm).1)) t ht
    have hp (t : ℝ) (ht : t ∈ Icc 0 s) : 0 < u t := by
      by_contra! h
      obtain ⟨v,hv,he⟩ := intermediate_value_Icc' ht.1
        (show ContinuousOn u (Icc 0 t) from Complex.continuous_re.comp_continuousOn
          (continuous_run (live_mono hl ht))) (show (0:ℝ) ∈ _ from ⟨h,hu0.symm ▸ hr₀.le⟩)
      have hv' : v ∈ Icc 0 s := ⟨hv.1,hv.2.trans ht.2⟩
      exact hr.nonzero hx hv.1 (live_mono hl hv') (Complex.ext he (hI v hv'))
    have he (t : ℝ) (ht : t ∈ Icc 0 s) : γ t = (u t:ℂ) := Complex.ext rfl (hI t ht)
    have he' (t : ℝ) (ht : t ∈ Icc 0 s) : ‖γ t‖ = u t := by
      rw [he t ht,Complex.norm_real,Real.norm_of_nonneg (hp t ht).le]
    have hanti : AntitoneOn u (Icc 0 s) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (Complex.continuous_re.comp_continuousOn (continuous_run hl))
        (fun t ht => (hdu t (interior_subset ht).1
          (live_mono hl (interior_subset ht))).hasDerivWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [he t ht']
          exact (hn _ ⟨hp t ht',((he' t ht').symm.trans_le (hb t ht')).trans_lt
            (lt_min_iff.mp hm).2⟩).le)
    have hs' := right_mem_Icc.mpr hs
    exact ⟨he s hs',hp s hs',(he' s hs').trans_le
      ((hanti (left_mem_Icc.mpr hs) hs' hs).trans_eq hu0)⟩
  have hbound (s : ℝ) (hs : 0 ≤ s) (hl : f.live ↑r s) : ‖γ s‖ ≤ R := by
    by_contra! h
    obtain ⟨t,ht,he,hb⟩ := first_exit hxr hs hl h.le
    exact hrR.not_ge (he.symm.trans_le (axis t ht.1 (live_mono hl ht) hb).2.2)
  have hl := f.continuation ↑r R hbound
  have haxis (s : ℝ) (hs : 0 ≤ s) := axis s hs (hl s hs)
    (fun t ht => hbound t ht.1 (hl t ht.1))
  have hu (s : ℝ) (hs : 0 ≤ s) : u s ∈ Ioo 0 a := by
    obtain ⟨he,hp,hb⟩ := haxis s hs
    rw [he,Complex.norm_real,Real.norm_of_nonneg hp.le] at hb
    exact ⟨hp,hb.trans_lt (hrR.trans (lt_min_iff.mp hm).2)⟩
  have ht := approach (u := u) (v := fun t : ℝ => (F t).re)
    (Complex.continuous_re.comp (hc.comp Complex.continuous_ofReal))
    (fun t ht => by rw [← (haxis t ht).1];exact hdu t ht (hl t ht)) hu hn
  apply hnd _ hx ⟨hl,?_⟩ ⟨1,norm_one,?_⟩
  · have ht' : Tendsto (fun t => (u t:ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht
    exact ht'.congr' ((eventually_ge_atTop 0).mono (fun t h => (haxis t h).1.symm))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    change (1:ℂ) = ‖γ t‖⁻¹ • γ t
    rw [(haxis t ht).1,Complex.norm_real,Real.norm_of_nonneg (hu t ht).1.le,
      Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hu t ht).1.ne')]

/-- If the normal velocity vanished on the positive axis, the tangential
velocity would carry an orbit into the origin along that axis in one
time direction. -/
theorem normal_nonzero (hr : f.Reverses b) (hd : f.Solves F) (hb : b.Solves (-F))
    (hc : Continuous F) (ha : AnalyticAt ℝ F 0)
    (hR : 0 < R) (hi : ∀ z, z ≠ 0 → ‖z‖ < R → F z ≠ 0)
    (hf : NoDirection f) (hback : NoDirection b) :
    ¬ ∀ᶠ r : ℝ in 𝓝 0, (F r).im = 0 := by
  intro hz
  rcases Transverse.sign_cases (g := fun z => (F z).re)
      ((Complex.reCLM.analyticAt _).comp ha) with h|⟨a,ha',h|h⟩
  · obtain ⟨s,hs,hh⟩ := Metric.eventually_nhds_iff.mp (h.and hz)
    obtain ⟨r,hr₀,hm⟩ := exists_between (lt_min hs hR)
    have hr' := lt_min_iff.mp hm
    have hd := hh (show dist r 0 < s by simpa [Real.dist_eq,abs_of_pos hr₀] using hr'.1)
    exact hi _ (Complex.ofReal_ne_zero.mpr hr₀.ne')
      (by simpa [Real.norm_of_nonneg hr₀.le] using hr'.2) (Complex.ext hd.1 hd.2)
  · exact forbidden hr.symm hb hc.neg ha.neg hback
      (hz.mono fun r hh => by simp [hh]) ha' (fun r hh => by simpa using h r hh)
  · exact forbidden hr hd hc ha hf hz ha' h

/-- The rational unit vector (1,0) always works, with either one of
the two orientations. -/
theorem transverse_axis (hr : f.Reverses b) (hd : f.Solves F) (hb : b.Solves (-F))
    (hc : Continuous F) (ha : AnalyticAt ℝ F 0)
    (hR : 0 < R) (hi : ∀ z, z ≠ 0 → ‖z‖ < R → F z ≠ 0)
    (hf : NoDirection f) (hback : NoDirection b) :
    ∃ s : ℝ, 0 < s ∧ s < R ∧
      ((∀ r ∈ Ioc 0 s, 0 < Cycle.speed F 1 (pt 1 r)) ∨
       (∀ r ∈ Ioc 0 s, Cycle.speed F 1 (pt 1 r) < 0)) := by
  obtain ⟨a,ha',h⟩ := (Transverse.sign_cases (g := fun z => (F z).im)
    ((Complex.imCLM.analyticAt _).comp ha)).resolve_left
    (normal_nonzero hr hd hb hc ha hR hi hf hback)
  obtain ⟨s,hs,hm⟩ := exists_between (lt_min ha' hR)
  obtain ⟨hs',hR'⟩ := lt_min_iff.mp hm
  exact ⟨s,hs,hR',h.imp (fun hp r hr => by
    simpa [Cycle.speed,pt] using hp r ⟨hr.1,hr.2.trans_lt hs'⟩)
    (fun hn r hr => by simpa [Cycle.speed,pt] using hn r ⟨hr.1,hr.2.trans_lt hs'⟩)⟩

end Plane.Monodromy
