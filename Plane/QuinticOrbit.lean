import Plane.QuinticField

/-!
# Attraction for every value of the parameter

The imaginary coordinate solves a scalar linear equation along any
trajectory. Off the real axis the slope is monotone. When the slope
stays bounded, the squared radius minus three times the slope is
nonincreasing. Its limit gives convergence without an appeal to
uniform continuity of the derivative.
-/

noncomputable section
namespace Plane.Quintic
open Evolution Real Set Filter Topology

abbrev path (a : ℝ) (z : ℂ) := (flow a).run z
def slope (z : ℂ) := z.re / z.im

variable {a : ℝ} {z : ℂ}

@[simp] theorem start (a : ℝ) (z : ℂ) : path a z 0 = z := (flow a).start _

theorem hd_y (a : ℝ) (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => (path a z s).im) (gain a (path a z t)*(path a z t).im) t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (derivative a z ht)

theorem vertical (a : ℝ) (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ c * (path a z t).im = z.im := by
  rcases ht.eq_or_lt with he|hp
  · exact ⟨1,one_pos,by simp [← he]⟩
  let g (u : ℝ) := gain a (path a z (max 0 u))
  have hc : ContinuousOn (path a z) (Ici 0) :=
    fun _ hu => (derivative a z hu).continuousAt.continuousWithinAt
  have hg : Continuous g := (show Continuous (gain a) by unfold gain; fun_prop).comp
    (hc.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t))
  let B (u : ℝ) := ∫ s in (0:ℝ)..u, g s
  let V (u : ℝ) := exp (-B u) * (path a z u).im
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivAt V 0 u := by
    have hb : HasDerivAt B (g u) u :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    convert! hb.neg.exp.mul (hd_y a z u hu) using 1
    simp only [g,max_eq_right hu,Pi.neg_apply]
    ring
  have hvc : ContinuousOn V (Icc 0 t) := fun u hu =>
    (hd u hu.1).continuousAt.continuousWithinAt
  obtain ⟨u,_,he⟩ := exists_hasDerivAt_eq_slope V (fun _ => 0) hp hvc
    (fun u hu => hd u hu.1.le)
  have h₀ : V 0 = z.im := by simp [V,B]
  rw [sub_zero,eq_div_iff hp.ne',zero_mul,h₀] at he
  exact ⟨exp (-B t),exp_pos _,sub_eq_zero.mp he.symm⟩

theorem vertical_ne (a : ℝ) (hz : z.im ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    (path a z t).im ≠ 0 := by
  obtain ⟨_,_,he⟩ := vertical a z t ht
  exact fun h => hz (by rw [← he,h,mul_zero])

theorem hd_slope (a : ℝ) (hz : z.im ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => slope (path a z s)) (shear (path a z t)) t := by
  have hx : HasDerivAt (fun s => (path a z s).re) ((field a (path a z t)).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (derivative a z ht)
  have hy := vertical_ne a hz t ht
  convert! hx.div (hd_y a z t ht) hy using 1
  rw [eq_div_iff (pow_ne_zero _ hy)]
  simp only [field]
  ring

theorem mono_slope (a : ℝ) (hz : z.im ≠ 0) :
    MonotoneOn (fun t => slope (path a z t)) (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (hd_slope a hz t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd_slope a hz t (interior_subset ht)).hasDerivWithinAt)
  intro t _
  unfold shear
  positivity

theorem unbounded_of_positive {p q : ℝ → ℝ} {T c : ℝ}
    (hd : ∀ t, T ≤ t → HasDerivAt p (q t) t)
    (hc : 0 < c) (hl : ∀ t, T ≤ t → c ≤ q t) (B : ℝ) :
    ∃ t, T ≤ t ∧ B < p t := by
  obtain ⟨t,ht⟩ := exists_gt (max T ((B-p T)/c+T))
  rw [max_lt_iff] at ht
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope p q ht.1
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt) (fun t ht => hd t ht.1.le)
  refine ⟨t,ht.1.le,?_⟩
  have h₁ := (le_div_iff₀ (sub_pos.mpr ht.1)).mp ((hl u hu.1.le).trans_eq he)
  have h₂ := (div_lt_iff₀ hc).mp (show (B-p T)/c < t-T by linarith [ht.2])
  linarith

private theorem radius_zero (ht : Tendsto (fun t => ‖path a z t‖^2) atTop (𝓝 0)) :
    (flow a).Attracted z := by
  refine ⟨complete a z,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  simpa [Real.sqrt_sq] using ht.sqrt

private theorem in_cone {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ t, T ≤ t → 2*(path a z t).im^2 ≤ (path a z t).re^2) :
    (flow a).Attracted z := by
  let R := fun t => ‖path a z t‖^2
  let q := fun t => rate a (path a z t)
  have hd (t : ℝ) (ht : T ≤ t) : HasDerivWithinAt R (q t) (Ici T) t :=
    (derivative a z (hT.trans ht)).norm_sq.hasDerivWithinAt
  have hb (t : ℝ) (ht : T ≤ t) : q t ≤ -(R t ^ 2 * R t) := by
    refine (rate_bound a _).trans ?_
    rw [mul_comm (R t ^ 2),← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold R
    linarith [hc t ht,sq_nonneg a,sq_nonneg (‖path a z t‖^2)]
  have hn (t : ℝ) : 0 ≤ R t := sq_nonneg _
  have hm := Escape.anti_ray hd (fun t ht => (hb _ ht).trans
    (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (hn t))))
  obtain ⟨L,hL,hlim,hl⟩ := Escape.anti_limit hm (fun t _ => hn t)
  apply radius_zero
  rcases hL.eq_or_lt with h|h
  · rwa [h]
  exact Escape.decay (sq_pos_of_pos h) hn hd fun t ht =>
    (hb t ht).trans (neg_le_neg (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h.le (hl t ht) _) (hn t)))


private theorem bounded_slope (hz : z.im ≠ 0)
    (hb : ∀ t, 0 ≤ t → slope (path a z t) < 2) :
    (flow a).Attracted z := by
  let V (t : ℝ) := ‖path a z t‖^2 - 3*slope (path a z t)
  let q (t : ℝ) := rate a (path a z t) - 3*shear (path a z t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt V (q t) (Ici 0) t :=
    ((derivative a z ht).norm_sq.sub ((hd_slope a hz t ht).const_mul 3)).hasDerivWithinAt
  have hm := Escape.anti_ray hd (fun _ _ => sub_nonpos.mpr (rate_shear _ _))
  obtain ⟨L,_,hL,_⟩ := Escape.anti_limit hm (b := -6)
    (fun t ht => by unfold V; linarith [hb t ht,sq_nonneg ‖path a z t‖])
  have hs : AntitoneOn (fun t => -slope (path a z t)) (Ici 0) :=
    fun _ hx _ hy hxy => neg_le_neg (mono_slope a hz hx hy hxy)
  obtain ⟨M,_,hM,_⟩ := Escape.anti_limit hs (b := -2) (fun t ht => neg_le_neg (hb t ht).le)
  have hR : Tendsto (fun t => ‖path a z t‖^2) atTop (𝓝 (L-3*M)) := by
    simpa only [V,mul_neg,sub_neg_eq_add,sub_add_cancel] using hL.sub (hM.const_mul 3)
  have hn : 0 ≤ L-3*M := ge_of_tendsto' hR (fun _ => sq_nonneg _)
  rcases hn.eq_or_lt with h|h
  · rw [← h] at hR
    exact radius_zero hR
  let c := (L-3*M)/4
  have hp : 0 < c := by unfold c; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and
    (hR.eventually (lt_mem_nhds (show 2*c < L-3*M by unfold c; linarith))))
  have hl (t : ℝ) (ht : T ≤ t) : min c (c^2) ≤ shear (path a z t) := by
    have h₁ : 2*c < ‖path a z t‖^2 := (hT t ht).2
    rw [norm_sq] at h₁
    unfold shear
    rcases le_total c ((path a z t).re^2) with he | he
    · exact (min_le_left _ _).trans (he.trans (le_add_of_nonneg_right (by positivity)))
    · have hy : c ≤ (path a z t).im^2 := by linarith
      refine (min_le_right _ _).trans ?_
      rw [show (path a z t).im^4 = ((path a z t).im^2)^2 by ring]
      exact (pow_le_pow_left₀ hp.le hy 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  obtain ⟨t,ht,he⟩ := unbounded_of_positive
    (fun u hu => hd_slope a hz u (hT u hu).1) (lt_min hp (sq_pos_of_pos hp)) hl 2
  exact ((hb t (hT t ht).1).not_ge he.le).elim

theorem attracted (a : ℝ) (z : ℂ) : (flow a).Attracted z := by
  by_cases hv : z.im = 0
  · refine in_cone (T := 0) le_rfl (fun t ht => ?_)
    obtain ⟨c,hc,he⟩ := vertical a z t ht
    have hy := (mul_eq_zero.mp (he.trans hv)).resolve_left hc.ne'
    simp [hy,sq_nonneg]
  by_cases hb : ∀ t, 0 ≤ t → slope (path a z t) < 2
  · exact bounded_slope hv hb
  push Not at hb
  obtain ⟨T,hT,ht⟩ := hb
  refine in_cone hT (fun t htt => ?_)
  have hs : 2 ≤ slope (path a z t) := ht.trans (mono_slope a hv hT (hT.trans htt) htt)
  have hx : slope (path a z t) * (path a z t).im = (path a z t).re :=
    div_mul_cancel₀ _ (vertical_ne a hv _ (hT.trans htt))
  rw [← hx,mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem basin (a : ℝ) (z : ℂ) : ODE.Basin (field a) z :=
  ((realizes a).basin z).mp (attracted a z)

theorem converges {γ : ℝ → ℂ} (hγ : ODE.Solves (field a) z γ) :
    Tendsto γ atTop (𝓝 0) := by
  refine (attracted a z).2.congr' ((eventually_ge_atTop (0:ℝ)).mono fun t ht => ?_)
  exact ((realizes a).maximal z γ hγ t ht).2

end Plane.Quintic
