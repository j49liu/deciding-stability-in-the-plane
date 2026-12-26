import Plane.MonodromyAngle

/-!
# Analytic sections on one side of an exceptional component

The time multiplier is allowed to have either sign and need not stay bounded
as the curve approaches zero. On a compact interval of original time its
absolute value has an upper bound, which suffices for the invariant case.
-/

noncomputable section
namespace Plane.BlowupLift
open Filter Set Topology

structure Arc (F : ℂ → ℂ) (z : ℝ → ℂ) (a : ℝ → ℝ) : Prop where
  analytic : AnalyticAt ℝ F 0
  limit : Tendsto z atTop (𝓝 0)
  regular : ∀ᶠ t in atTop, z t ≠ 0 ∧ a t ≠ 0 ∧ ContinuousAt a t ∧
    HasDerivAt z (a t • F (z t)) t

def FixedSign (u : ℝ → ℝ) : Prop :=
  (∀ᶠ t in atTop, u t = 0) ∨ (∀ᶠ t in atTop, 0 < u t) ∨ (∀ᶠ t in atTop, u t < 0)

variable {u d a x : ℝ → ℝ} {z : ℝ → ℂ} {F : ℂ → ℂ}

theorem strict (hc : ∀ᶠ t in atTop, ContinuousAt u t) (hn : ∀ᶠ t in atTop, u t ≠ 0) :
    (∀ᶠ t in atTop, 0 < u t) ∨ (∀ᶠ t in atTop, u t < 0) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hc.and hn)
  have hv : ContinuousOn u (Ici T) := fun t ht => (hT t ht).1.continuousWithinAt
  rcases lt_or_gt_of_ne (hT T le_rfl).2 with h|h
  · right
    filter_upwards [eventually_ge_atTop T] with t ht
    by_contra! hp
    obtain ⟨q,hq,hq'⟩ := isPreconnected_Ici.intermediate_value
      (mem_Ici.mpr (le_refl T)) (mem_Ici.mpr ht) hv ⟨h.le,hp⟩
    exact (hT q hq).2 hq'
  · left
    filter_upwards [eventually_ge_atTop T] with t ht
    by_contra! hp
    obtain ⟨q,hq,hq'⟩ := isPreconnected_Ici.intermediate_value
      (mem_Ici.mpr ht) (mem_Ici.mpr (le_refl T)) hv ⟨hp,h.le⟩
    exact (hT q hq).2 hq'

theorem fixed_of_crossings (hd : ∀ᶠ t in atTop, HasDerivAt u (d t) t)
    (hs : (∀ᶠ t in atTop, u t = 0 → 0 < d t) ∨
      (∀ᶠ t in atTop, u t = 0 → d t < 0)) : FixedSign u := by
  right
  refine strict (hd.mono fun _ h => h.continuousAt) (not_frequently.mp ?_)
  rcases hs with h|h
  · exact Monodromy.single hd h
  intro hf
  apply Monodromy.single (u := fun t => -u t) (d := fun t => -d t)
    (hd.mono fun _ h => h.neg) (h.mono fun _ h he => neg_pos.mpr (h (neg_eq_zero.mp he)))
  exact hf.mono fun _ h => neg_eq_zero.mpr h

theorem fixed_of_bound (hd : ∀ᶠ t in atTop, HasDerivAt u (d t) t)
    (hc : ∀ᶠ t in atTop, ContinuousAt a t)
    (hb : ∀ᶠ t in atTop, ‖d t‖ ≤ a t * ‖u t‖) : FixedSign u := by
  by_cases hf : ∃ᶠ t in atTop, u t = 0
  · left
    obtain ⟨T,hT⟩ := eventually_atTop.mp (hd.and (hc.and hb))
    obtain ⟨s,hs,hu⟩ := frequently_atTop.mp hf T
    filter_upwards [eventually_ge_atTop s] with t ht
    obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
      (show ContinuousOn a (Icc s t) from fun v hv =>
        (hT v (hs.trans hv.1)).2.1.continuousWithinAt)
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun v hv => (hT v (hs.trans hv.1)).1.continuousAt.continuousWithinAt)
      (fun v hv => (hT v (hs.trans hv.1)).1.hasDerivWithinAt) hu
      (K := a r) (f' := d) ?_ t (right_mem_Icc.mpr ht)
    exact fun v hv => (hT v (hs.trans hv.1)).2.2.trans
      (mul_le_mul_of_nonneg_right (hr (show v ∈ Icc s t from ⟨hv.1,hv.2.le⟩)) (norm_nonneg _))
  exact .inr (strict (hd.mono fun _ h => h.continuousAt) (not_frequently.mp hf))

private theorem analytic_test {g : ℝ → ℝ} (ha : AnalyticAt ℝ g 0)
    (ht : Tendsto x atTop (𝓝 0)) (hp : ∀ᶠ t in atTop, 0 < x t) :
    FixedSign (fun t => g (x t)) := by
  have h : AnalyticAt ℝ (fun w : ℂ => g w.re) 0 :=
    ha.comp (f := (Complex.reCLM : ℂ → ℝ)) (Complex.reCLM.analyticAt 0)
  rcases Transverse.sign_cases h with h|⟨b,hb,h⟩
  · exact .inl (ht.eventually h)
  right
  have he : ∀ᶠ t in atTop, x t ∈ Ioo 0 b := hp.and (ht.eventually_lt_const hb)
  exact h.imp (fun h => he.mono fun _ h' => h _ h') (fun h => he.mono fun _ h' => h _ h')

theorem analytic_sign {g : ℝ → ℝ} (ha : AnalyticAt ℝ g 0)
    (ht : Tendsto x atTop (𝓝 0)) (hc : ∀ᶠ t in atTop, ContinuousAt x t)
    (hn : ∀ᶠ t in atTop, x t ≠ 0) : FixedSign (fun t => g (x t)) := by
  rcases strict hc hn with h|h
  · exact analytic_test ha ht h
  have hg : AnalyticAt ℝ (fun r => g (-r)) 0 :=
    (show AnalyticAt ℝ g (-(0:ℝ)) by simpa).comp analyticAt_id.neg
  simpa using analytic_test hg (x := fun t => -x t) (by simpa using ht.neg)
    (h.mono fun _ h => neg_pos.mpr h)

end Plane.BlowupLift
