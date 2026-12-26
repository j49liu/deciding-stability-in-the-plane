import Plane.MonodromyDirection
import Plane.RayHeight
import Plane.BlowupLift

/-!
# Direction of an analytic orbit avoiding a curved slit

Take the reference direction opposite the limiting slit. Subtract the
two arguments of the orbit and the reference direction in the same
moving chart. The resulting angle has the usual angular velocity,
even when the slit is only continuous.
-/
noncomputable section
namespace Plane.Sector
open Evolution Slit Monodromy Filter Topology Set
open scoped ComplexConjugate

variable {γ V : ℝ → ℂ} {w z : ℂ} {t : ℝ}

/-- The multiplier determined by the moving chart cancels in the
exponential of the logarithm difference. -/
theorem moving_angle_deriv (hd : HasDerivAt γ z t) (hz : γ t ≠ 0)
    (hc : ContinuousAt V t) (hu : ‖V t‖ = 1) (hw : ‖w‖ = 1)
    (hs : ¬ On (V t) (γ t)) (hr : ¬ On (V t) w) :
    HasDerivAt (fun s => phase (V s) (γ s) - phase (V s) w) (z / γ t).im t := by
  let m := fun s => -conj (V s)
  let L := fun s => Complex.log (γ s * m s) - Complex.log (w * m s)
  have hm : ContinuousAt m t := hc.star.neg
  have hm₀ : m t ≠ 0 := by simp [m,unit_ne hu]
  have hL : ContinuousAt L t :=
    ((hd.continuousAt.mul hm).clog (slit hu hz hs)).sub
      ((continuousAt_const.mul hm).clog (slit hu (unit_ne hw) hr))
  have hexp (s : ℝ) (hγ : γ s ≠ 0) (hm' : m s ≠ 0) : Complex.exp (L s) = γ s / w := by
    unfold L
    rw [Complex.exp_sub,Complex.exp_log (mul_ne_zero hγ hm'),
      Complex.exp_log (mul_ne_zero (unit_ne hw) hm'),mul_div_mul_right _ _ hm']
  have hv : Tendsto (fun s => (L s - L t).im) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self,Complex.zero_im,Function.comp_def] using
      (Complex.continuous_im.tendsto _).comp (hL.tendsto.sub_const (L t))
  have hh := (hd.div_const (γ t)).clog_real (by
    rw [div_self hz]; exact Complex.one_mem_slitPlane)
  rw [div_div_div_cancel_right₀ hz] at hh
  have hder : HasDerivAt L (z / γ t) t := by
    refine (hh.add_const (L t)).congr_of_eventuallyEq ?_
    filter_upwards [hv.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos),
      hd.continuousAt.eventually_ne hz, hm.eventually_ne hm₀] with s hπ hγ hm'
    have he : Complex.exp (L s - L t) = γ s / γ t := by
      rw [Complex.exp_sub,hexp _ hγ hm',hexp _ hz hm₀,div_div_div_cancel_right₀ (unit_ne hw)]
    rw [← he,Complex.log_exp hπ.1 hπ.2.le,sub_add_cancel]
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hder

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {x : ℂ}

private theorem tail_direction (hr : f.Reverses b) (hd : f.Solves F)
    (ha : AnalyticAt ℝ F 0) (hx : x ≠ 0) (ht : f.Attracted x)
    (hw : ‖w‖ = 1) (hn : ∀ᶠ t in atTop, ¬ On w (f.run x t)) : f.HasDirection x := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and hn)
  have hp := (hT T le_rfl).1
  have hs (s : ℝ) (h : 0 < s) : ¬ On w (f.run (f.run x T) s) := by
    rw [← f.evolve x T s hp h.le (ht.1 _ (add_nonneg hp h.le))]
    exact (hT _ (le_add_of_nonneg_right h.le)).2
  obtain ⟨a,h₁,h₂⟩ := Monodromy.direction hr hd ha hw
    (hr.nonzero hx hp (ht.1 _ hp)) (Ray.attracted_after ht hp) hs
  refine ⟨a,h₁,(h₂.comp (tendsto_atTop_add_const_left _ (-T) tendsto_id)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht'
  have h := f.evolve x T (-T+t) hp (by linarith) (ht.1 _ (by linarith))
  rw [add_neg_cancel_left] at h
  simp only [Function.comp_apply,id,Directions,← h]

private theorem on_eq (hw : ‖w‖ = 1) (h : On w z) : ‖z‖⁻¹ • z = w := by
  obtain ⟨r,hr,rfl⟩ := h
  rw [norm_pt hw hr.le,inv_smul_eq_iff₀ hr.ne',Complex.real_smul]
  rfl


private theorem invariant_tail {g : ℂ → ℝ} (ha : AnalyticAt ℝ g 0)
    (ht : Tendsto γ atTop (𝓝 0))
    (hd : ∀ᶠ t in atTop, HasDerivAt (fun s => (γ s).im) (g (γ t)) t)
    (hz : ∀ᶠ r : ℝ in 𝓝 0, g r = 0) (hf : ∃ᶠ t in atTop, (γ t).im = 0) :
    ∀ᶠ t in atTop, (γ t).im = 0 := by
  obtain ⟨K,S,hS,hK⟩ := (ha.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hr : Tendsto (fun t => (γ t).re) atTop (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp ht
  have hr' : Tendsto (fun t => ((γ t).re:ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hb : ∀ᶠ t in atTop, ‖g (γ t)‖ ≤ (K:ℝ) * ‖(γ t).im‖ := by
    filter_upwards [hr.eventually hz,hr'.eventually_mem hS,ht.eventually_mem hS] with t h₀ hx hy
    have he : γ t - (γ t).re = ((γ t).im:ℂ)*Complex.I := by
      linear_combination -(Complex.re_add_im (γ t))
    have hh := lipschitzOnWith_iff_norm_sub_le.mp hK hy hx
    rwa [h₀,sub_zero,he,norm_mul,Complex.norm_real,Complex.norm_I,mul_one] at hh
  rcases BlowupLift.fixed_of_bound hd (a := fun _ => K)
    (Eventually.of_forall (fun _ => continuousAt_const)) hb with h|h|h
  · exact h
  · exact (hf (h.mono fun _ h => h.ne')).elim
  · exact (hf (h.mono fun _ h => h.ne)).elim

private def normal (F : ℂ → ℂ) (w z : ℂ) := (F (z*w) * w⁻¹).im

private theorem normal_analytic (ha : AnalyticAt ℝ F 0) (w : ℂ) :
    AnalyticAt ℝ (normal F w) 0 := by
  have h₀ : AnalyticAt ℝ (fun z : ℂ => z*w) 0 := analyticAt_id.mul analyticAt_const
  have h₁ : AnalyticAt ℝ F ((0:ℂ)*w) := by simpa using ha
  have h₂ : AnalyticAt ℝ (fun z : ℂ => F (z*w)) 0 := h₁.comp (f := fun z => z*w) h₀
  exact (Complex.imCLM.analyticAt _).comp (h₂.mul analyticAt_const)

private theorem velocity (hz : z ≠ 0) (he : ‖z‖⁻¹ • z = w) :
    (F z / z).im = normal F w ‖z‖ / ‖z‖ := by
  have hpos := norm_ne_zero_iff.mpr hz
  rw [normal,← he,Complex.real_smul,Complex.ofReal_inv,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hpos),mul_inv_rev,inv_inv,← mul_assoc,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
    mul_div_cancel_right₀ _ hpos,div_eq_mul_inv]

private theorem invariant_direction (hr : f.Reverses b) (hd : f.Solves F)
    (ha : AnalyticAt ℝ F 0) (hx : x ≠ 0) (ht : f.Attracted x)
    (hw : ‖w‖ = 1) (hf : ∃ᶠ t in atTop, On w (f.run x t))
    (hz : ∀ᶠ r : ℝ in 𝓝 0, normal F w r = 0) : f.HasDirection x := by
  let γ := fun t => f.run x t * w⁻¹
  have ht' : Tendsto γ atTop (𝓝 0) := by simpa [γ] using ht.2.mul_const w⁻¹
  have hd' : ∀ᶠ t in atTop, HasDerivAt (fun s => (γ s).im) (normal F w (γ t)) t := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht₀
    have h := (hd x t ht₀ (ht.1 _ ht₀)).mul_const w⁻¹
    have he : γ t*w = f.run x t := by simp [γ,unit_ne hw]
    rw [normal,he]
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hf' : ∃ᶠ t in atTop, (γ t).im = 0 := by
    apply (hf.and_eventually (eventually_ge_atTop 0)).mono
    rintro t ⟨h,h'⟩
    exact ((Transverse.ray (hr.nonzero hx h' (ht.1 _ h')) hw).mp (on_eq hw h)).1
  have he := invariant_tail (normal_analytic ha w) ht' hd' hz hf'
  refine tail_direction hr hd ha hx ht (w := Complex.I*w) (by simp [hw]) ?_
  filter_upwards [he] with t h hon
  obtain ⟨r,hr',hr''⟩ := hon
  have hg : γ t = (r:ℂ)*Complex.I := by
    simp [γ,hr'',pt,← mul_assoc,unit_ne hw]
  rw [hg,Complex.mul_I_im,Complex.ofReal_re] at h
  exact hr'.ne' h


/-- A continuous slit specified by one unit direction on every circle
prevents an analytic orbit approaching zero from winding indefinitely. -/
theorem direction {v : ℝ → ℂ} (hr : f.Reverses b) (hd : f.Solves F)
    (ha : AnalyticAt ℝ F 0) (hx : x ≠ 0) (ht : f.Attracted x)
    (hv : ContinuousOn v (Ici 0)) (hu : ∀ r, 0 ≤ r → ‖v r‖ = 1)
    (hn : ∀ t, 0 < t → ¬ On (v ‖f.run x t‖) (f.run x t)) : f.HasDirection x := by
  let w := -v 0
  have hw : ‖w‖ = 1 := (norm_neg _).trans (hu _ le_rfl)
  by_cases hf : ∃ᶠ t in atTop, On w (f.run x t)
  case neg => exact tail_direction hr hd ha hx ht hw (not_frequently.mp hf)
  have hp (t : ℝ) (h : 0 ≤ t) := hr.nonzero hx h (ht.1 _ h)
  let V := fun t => v ‖f.run x t‖
  have hU (t : ℝ) : ‖V t‖ = 1 := hu _ (norm_nonneg _)
  have hc : Continuous (fun z : ℂ => v ‖z‖) :=
    hv.comp_continuous continuous_norm (fun z => norm_nonneg z)
  have hV : Tendsto V atTop (𝓝 (v 0)) := by
    simpa only [Function.comp_def,norm_zero,V] using (hc.tendsto 0).comp ht.2
  have hne : v 0 ≠ w := (neg_ne_self.mpr (unit_ne (hu 0 le_rfl))).symm
  have havoid : ∀ᶠ t in atTop, ¬ On (V t) w := by
    filter_upwards [hV.eventually_ne hne] with t ht' hon
    exact ht' (by simpa [hw] using (on_eq (hU t) hon).symm)
  let q := fun t => phase (V t) (f.run x t) - phase (V t) w
  let d := fun t => (F (f.run x t) / f.run x t).im
  have hq (t : ℝ) (h : 0 ≤ t) : q t = 0 ↔ f.Directions x t = w :=
    sub_eq_zero.trans (angle_eq (hU t) hw (hp _ h))
  have hq' : ∃ᶠ t in atTop, q t = 0 :=
    (hf.and_eventually (eventually_ge_atTop 0)).mono fun t h => (hq _ h.2).mpr (on_eq hw h.1)
  have hder : ∀ᶠ t in atTop, HasDerivAt q (d t) t := by
    filter_upwards [eventually_gt_atTop 0,havoid] with t ht₀ hs
    have hrun := hd x t ht₀.le (ht.1 _ ht₀.le)
    have hct : ContinuousAt V t := hc.continuousAt.comp hrun.continuousAt
    exact moving_angle_deriv hrun (hp _ ht₀.le) hct (hU t) hw (hn t ht₀) hs
  rcases Transverse.sign_cases (normal_analytic ha w) with h|⟨R,hR,h|h⟩
  · exact invariant_direction hr hd ha hx ht hw hf h
  · exfalso
    refine single hder ?_ hq'
    filter_upwards [ht.small hR,eventually_ge_atTop (0:ℝ)] with t ht' h₀ he
    have hpos := norm_pos_iff.mpr (hp t h₀)
    rw [show d t = normal F w ‖f.run x t‖ / ‖f.run x t‖ from
      velocity (hp _ h₀) ((hq _ h₀).mp he)]
    exact div_pos (h _ ⟨hpos,ht'⟩) hpos
  · exfalso
    refine single (u := fun t => -q t) (d := fun t => -d t)
      (hder.mono fun _ h => h.neg) ?_ (hq'.mono fun _ h => neg_eq_zero.mpr h)
    filter_upwards [ht.small hR,eventually_ge_atTop (0:ℝ)] with t ht' h₀ he
    have hpos := norm_pos_iff.mpr (hp t h₀)
    rw [show d t = normal F w ‖f.run x t‖ / ‖f.run x t‖ from
      velocity (hp _ h₀) ((hq _ h₀).mp (neg_eq_zero.mp he))]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (h _ ⟨hpos,ht'⟩) hpos)

end Plane.Sector
