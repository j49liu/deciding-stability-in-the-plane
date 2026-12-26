import Plane.CircuitHyperClock
import Plane.CircuitHyperOrder

/-! # Strict increase of the hyperbolic transition in the entrance coordinate -/

noncomputable section
namespace Plane.Foliate.Circuit.Hyper
open Filter Topology Real Set

variable {a : ℂ → ℝ} {h k : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {b c L r t : ℝ}

private theorem below (hb : 0 < b) (hL : 0 < L) (hr : 0 < r) (ht : 0 < t) :
    barrier b L r t < b :=
  mul_lt_of_lt_one_right hb (exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hr hL)) ht))

private def clockVelocity (f : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) :=
  f (c * exp (-p.1),p.2)

private theorem clockVelocity_analytic {y : ℝ} (hf : AnalyticAt ℝ f (profile c L t,y)) :
    AnalyticAt ℝ (clockVelocity f c) (L*(1-t),y) := by
  apply hf.comp_of_eq ((analyticAt_const.fun_mul analyticAt_fst.neg.rexp).prod analyticAt_snd)
  simp [profile]

theorem Normal.strictAnti (he : Normal a h k f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b c : ℝ, b ∈ Ioo 0 ε → c ∈ Ioo 0 ε →
      ∀ E : ℝ → ℝ, (∀ L : ℝ, 0 < L → ∃ z : ℝ → ℝ, z 0 = b ∧ z 1 = E L ∧
        ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt z (damped f c (a 0) L t (z t)) t) →
        StrictAntiOn E (Ioi 0) := by
  obtain ⟨δ,hδ,hs⟩ := he.damped_box (U := Set.univ) univ_mem
  have hsnd : Tendsto (@Prod.snd ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_snd
  obtain ⟨u,hu,hf⟩ := Metric.eventually_nhds_iff.mp
    (he.kernel_analytic.eventually_analyticAt.and (hsnd.eventually he.axis))
  refine ⟨min δ u,lt_min hδ hu,?_⟩
  intro b c hb hc E hE
  apply endpoint_strictAnti (V := clockVelocity f c) (b := b)
  intro L hL
  obtain ⟨z,hz,hz',hd⟩ := hE L hL
  have hh := hs b c L ⟨hb.1,(lt_min_iff.mp hb.2).1⟩ ⟨hc.1,(lt_min_iff.mp hc.2).1⟩ hL z hz hd
  refine ⟨z,hz,hz',fun t ht => (hh t (Ioc_subset_Icc_self ht)).2.1.trans_lt
    (below hb.1 hL (half_pos he.positive_rate) ht.1),?_⟩
  intro t ht
  have hx := profile_bounds hc.1 hL ht
  have hy := (hh t ht).1
  have hmem : dist (profile c L t,z t) 0 < u := by
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hx.1,abs_of_pos hy.1]
    exact max_lt (hx.2.trans_lt (lt_min_iff.mp hc.2).2) (hy.2.trans_lt (lt_min_iff.mp hb.2).2)
  obtain ⟨ha,h₀⟩ := hf hmem
  refine ⟨?_,ClockRegular.of_analytic (clockVelocity_analytic ha)⟩
  change f (0,z t) = -a 0 * z t at h₀
  convert! hd t ht using 1
  simp only [clockVelocity,damped,profile,h₀,neg_mul]
  ring

theorem section_mono {E : ℝ → ℝ} (he : StrictAntiOn E (Ioi 0)) (hc : 0 < c) :
    StrictMonoOn (fun x => E (log (c/x))) (Ioo 0 c) := by
  intro x hx y hy hxy
  exact he (profile_ends hy).1 (profile_ends hx).1
    (log_lt_log (div_pos hc hy.1) (div_lt_div_of_pos_left hc hx.1 hxy))

/-- All admissible damped endpoint maps on these sections give increasing
positive transitions extending continuously to zero at the singular end. -/
theorem Normal.transition (he : Normal a h k f) {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b c : ℝ, b ∈ Ioo 0 ε → c ∈ Ioo 0 ε →
      ∀ E : ℝ → ℝ, (∀ L : ℝ, 0 < L → ∃ z : ℝ → ℝ, z 0 = b ∧ z 1 = E L ∧
        ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt z (damped f c (a 0) L t (z t)) t) →
        StrictMonoOn (fun x => E (log (c/x))) (Ioo 0 c) ∧
        Tendsto (fun x => E (log (c/x))) (𝓝[>] 0) (𝓝[>] 0) ∧
        ∀ x ∈ Ioo 0 c, ∃ w : ℝ → ℂ, w 0 = inverse k (x,b) ∧
          w 1 = inverse k (c,E (log (c/x))) ∧
          ∀ t ∈ Icc (0:ℝ) 1, w t ∈ U ∧ 0 < (w t).re ∧ 0 < (w t).im ∧
            HasDerivAt w (log (c/x) • field a (w t)) t := by
  obtain ⟨δ,hδ,hs⟩ := he.strictAnti
  obtain ⟨u,hu,ht⟩ := he.traversal hU
  refine ⟨min δ u,lt_min hδ hu,?_⟩
  intro b c hb hc E hE
  exact ⟨section_mono (hs b c ⟨hb.1,(lt_min_iff.mp hb.2).1⟩
    ⟨hc.1,(lt_min_iff.mp hc.2).1⟩ E hE) hc.1,
    ht b c ⟨hb.1,(lt_min_iff.mp hb.2).2⟩ ⟨hc.1,(lt_min_iff.mp hc.2).2⟩ E hE⟩

end Plane.Foliate.Circuit.Hyper
