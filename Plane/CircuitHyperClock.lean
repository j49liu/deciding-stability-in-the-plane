import Plane.CircuitHyper

/-! # Uniform bounds and time change for the hyperbolic corner

For every positive length, a scalar solution of the damped model stays
in the same local chart. Exponential barriers give both positivity
and the decay of the exit height as the length increases.
-/

noncomputable section
namespace Plane.Foliate.Circuit.Hyper
open Filter Topology Real Set

def profile (c L t : ℝ) := c * exp (-L * (1-t))

def damped (f : ℝ × ℝ → ℝ) (c lam L t z : ℝ) :=
  -(lam*L)*z + L*(f (profile c L t,z) - f (0,z))

def lift (k : ℝ → ℝ) (c L : ℝ) (z : ℝ → ℝ) (t : ℝ) : ℂ :=
  inverse k (profile c L t,z t)

def barrier (b L r t : ℝ) := b * exp (-(r*L)*t)

variable {a : ℂ → ℝ} {h k : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {b c L r t : ℝ} {z : ℝ → ℝ}

theorem profile_deriv (c L t : ℝ) : HasDerivAt (profile c L) (L * profile c L t) t := by
  convert! ((((hasDerivAt_id' t).const_sub 1).const_mul (-L)).exp.const_mul c) using 1
  unfold profile
  ring

theorem profile_bounds (hc : 0 < c) (hL : 0 < L) (ht : t ∈ Icc (0:ℝ) 1) :
    profile c L t ∈ Ioc 0 c := by
  refine ⟨mul_pos hc (exp_pos _),mul_le_of_le_one_right hc.le (exp_le_one_iff.mpr ?_)⟩
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) (sub_nonneg.mpr ht.2)

theorem profile_ends {x : ℝ} (hx : x ∈ Ioo 0 c) :
    0 < log (c/x) ∧ profile c (log (c/x)) 0 = x ∧ profile c (log (c/x)) 1 = c := by
  have hc := hx.1.trans hx.2
  refine ⟨log_pos ((one_lt_div hx.1).mpr hx.2),?_,by simp [profile]⟩
  simp only [profile,sub_zero,mul_one,exp_neg,exp_log (div_pos hc hx.1)]
  have := hx.1
  field_simp

theorem barrier_deriv (b L r t : ℝ) :
    HasDerivAt (barrier b L r) (-(r*L) * barrier b L r t) t := by
  convert! (((hasDerivAt_id' t).const_mul (-(r*L))).exp.const_mul b) using 1
  unfold barrier
  ring

theorem barrier_bounds (hb : 0 < b) (hL : 0 < L) (hr : 0 < r) (ht : 0 ≤ t) :
    barrier b L r t ∈ Ioc 0 b := by
  refine ⟨mul_pos hb (exp_pos _),mul_le_of_le_one_right hb.le (exp_le_one_iff.mpr ?_)⟩
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hr hL).le) ht

private theorem sandwich {V : ℝ → ℝ → ℝ} {lam : ℝ} (hl : 0 < lam)
    (hb : 0 < b) (hL : 0 < L) (hz : z 0 = b)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt z (V t (z t)) t)
    (he : ∀ t ∈ Icc (0:ℝ) 1, ∀ w ∈ Ioc 0 b,
      ∃ u, u ∈ Ioo (lam/2) (2*lam) ∧ V t w = -(u*L)*w) :
    ∀ t ∈ Icc (0:ℝ) 1, z t ∈ Ioc 0 b ∧ z t ≤ barrier b L (lam/2) t := by
  have hu : ∀ t ∈ Icc (0:ℝ) 1, z t ≤ barrier b L (lam/2) t := by
    apply image_le_of_deriv_right_lt_deriv_boundary (f' := fun t => V t (z t))
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [hz,barrier]) (barrier_deriv b L (lam/2))
    intro t ht ht'
    rw [ht']
    obtain ⟨u,hu,he'⟩ := he t (Ico_subset_Icc_self ht) _
      (barrier_bounds hb hL (half_pos hl) ht.1)
    rw [he']
    exact mul_lt_mul_of_pos_right (neg_lt_neg (mul_lt_mul_of_pos_right hu.1 hL))
      (barrier_bounds hb hL (half_pos hl) ht.1).1
  have hl' : 0 < 2*lam := by positivity
  have hv : ∀ t ∈ Icc (0:ℝ) 1, -z t ≤ -barrier b L (2*lam) t := by
    apply image_le_of_deriv_right_lt_deriv_boundary (f := fun t => -z t)
      (f' := fun t => -V t (z t)) (B := fun t => -barrier b L (2*lam) t)
      (fun t ht => (hd t ht).neg.continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).neg.hasDerivWithinAt)
      (by simp [hz,barrier]) (fun t => (barrier_deriv b L (2*lam) t).neg)
    intro t ht ht'
    rw [neg_inj.mp ht']
    obtain ⟨u,hu,he'⟩ := he t (Ico_subset_Icc_self ht) _ (barrier_bounds hb hL hl' ht.1)
    rw [he',neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_right (neg_lt_neg (mul_lt_mul_of_pos_right hu.2 hL))
      (barrier_bounds hb hL hl' ht.1).1
  intro t ht
  exact ⟨⟨(barrier_bounds hb hL hl' ht.1).1.trans_le (neg_le_neg_iff.mp (hv t ht)),
    (hu t ht).trans (barrier_bounds hb hL (half_pos hl) ht.1).2⟩,hu t ht⟩


private structure Ready (a : ℂ → ℝ) (h k : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (U : Set ℂ) (p : ℝ × ℝ) : Prop where
  rate_mem : rate a k p ∈ Ioo (a 0/2) (2*a 0)
  value : f p = -rate a k p * p.2
  axis : f (0,p.2) = -a 0 * p.2
  mem : inverse k p ∈ U
  analytic : AnalyticAt ℝ (inverse k) p
  right : change h (inverse k p) = p
  push : fderiv ℝ (inverse k) p (p.1,f p) = field a (inverse k p)

private theorem Normal.ready (he : Normal a h k f) {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ∀ᶠ p in 𝓝 (0:ℝ × ℝ), Ready a h k f U p := by
  have hz : inverse k 0 = 0 := Complex.ext rfl he.origin
  have ht : Tendsto (inverse k) (𝓝 0) (𝓝 0) := by
    simpa only [hz] using (inverse_analytic he.inverse).continuousAt.tendsto
  have hr : rate a k 0 = a 0 := by
    change a 0 * a (inverse k 0) / vertical a (k 0) = a 0
    rw [hz,he.origin]
    exact mul_div_cancel_right₀ _ he.positive_rate.ne'
  have hu : rate a k 0 < 2*a 0 := by rw [hr]; linarith [he.positive_rate]
  have hs : Tendsto (@Prod.snd ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_snd
  filter_upwards [he.rate_analytic.continuousAt.eventually (gt_mem_nhds hu),he.damping,
    hs.eventually he.axis,ht hU,(inverse_analytic he.inverse).eventually_analyticAt,he.backward]
    with p hr' hd ha hp hi hb
  exact ⟨⟨hd.1,hr'⟩,hd.2,ha,hp,hi,hb.1,hb.2⟩

private theorem Ready.velocity {U : Set ℂ} {y : ℝ}
    (hr : Ready a h k f U (profile c L t,y)) :
    damped f c (a 0) L t y = -(rate a k (profile c L t,y) * L) * y := by
  have ha : f (0,y) = -a 0*y := hr.axis
  unfold damped
  rw [hr.value,ha]
  simp only
  ring

/-- A trajectory of the damped model lifts to the original saddle field
on the entire closed traversal. The chart and section bounds are uniform
in the positive length L. -/
theorem Normal.damped_box (he : Normal a h k f) {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b c L : ℝ, b ∈ Ioo 0 ε → c ∈ Ioo 0 ε → 0 < L →
      ∀ z : ℝ → ℝ, z 0 = b →
        (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt z (damped f c (a 0) L t (z t)) t) →
        ∀ t ∈ Icc (0:ℝ) 1, z t ∈ Ioc 0 b ∧ z t ≤ barrier b L (a 0/2) t ∧
          lift k c L z t ∈ U ∧ 0 < (lift k c L z t).re ∧ 0 < (lift k c L z t).im ∧
          change h (lift k c L z t) = (profile c L t,z t) ∧
          HasDerivAt (lift k c L z) (L • field a (lift k c L z t)) t := by
  obtain ⟨ε,hε,hu⟩ := Metric.eventually_nhds_iff.mp (he.ready hU)
  refine ⟨ε,hε,?_⟩
  intro b c L hb hc hL z hz hd
  have hr (t) (ht : t ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Ioc 0 b) :
      Ready a h k f U (profile c L t,y) := by
    have hx := profile_bounds hc.1 hL ht
    apply hu
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    rw [abs_of_pos hx.1,abs_of_pos hy.1]
    exact max_lt (hx.2.trans_lt hc.2) (hy.2.trans_lt hb.2)
  have hbar := sandwich he.positive_rate hb.1 hL hz hd
    (fun t ht y hy => ⟨_,(hr t ht y hy).rate_mem,(hr t ht y hy).velocity⟩)
  intro t ht
  obtain ⟨hy,hb'⟩ := hbar t ht
  let p := (profile c L t,z t)
  have hp : Ready a h k f U p := hr t ht _ hy
  have hi : h (lift k c L z t).im = z t := congrArg Prod.snd hp.right
  refine ⟨hy,hb',hp.mem,(profile_bounds hc.1 hL ht).1,
    (he.positive _).mp (hi.trans_gt hy.1),hp.right,?_⟩
  have hv : damped f c (a 0) L t (z t) = L * f p := by
    rw [hp.velocity,hp.value]
    change -(rate a k p * L) * p.2 = _
    ring
  have hd' := hd t ht
  rw [hv] at hd'
  have hw : HasDerivAt (fun u => (profile c L u,z u)) (L • (p.1,f p)) t :=
    (profile_deriv c L t).prodMk hd'
  have hh := hp.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt t hw
  rw [map_smul,hp.push] at hh
  exact hh


theorem length_tends (hc : 0 < c) :
    Tendsto (fun x => log (c/x)) (𝓝[>] 0) atTop := by
  simp only [div_eq_mul_inv]
  exact tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)

theorem barrier_tends (b : ℝ) (hr : 0 < r) :
    Tendsto (fun L => barrier b L r 1) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℝ => -(r*L)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hr)
  simpa [barrier] using (tendsto_exp_atBot.comp ht).const_mul b

/-- Once a damped endpoint is supplied, it gives a local positive transition
for the saddle, with the prescribed entrance and exit sections. -/
theorem Normal.traversal (he : Normal a h k f) {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b c : ℝ, b ∈ Ioo 0 ε → c ∈ Ioo 0 ε →
      ∀ E : ℝ → ℝ, (∀ L : ℝ, 0 < L → ∃ z : ℝ → ℝ, z 0 = b ∧ z 1 = E L ∧
        ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt z (damped f c (a 0) L t (z t)) t) →
        Tendsto (fun x => E (log (c/x))) (𝓝[>] 0) (𝓝[>] 0) ∧
        ∀ x ∈ Ioo 0 c, ∃ w : ℝ → ℂ, w 0 = inverse k (x,b) ∧
          w 1 = inverse k (c,E (log (c/x))) ∧
          ∀ t ∈ Icc (0:ℝ) 1, w t ∈ U ∧ 0 < (w t).re ∧ 0 < (w t).im ∧
            HasDerivAt w (log (c/x) • field a (w t)) t := by
  obtain ⟨ε,hε,hs⟩ := he.damped_box hU
  refine ⟨ε,hε,?_⟩
  intro b c hb hc E hE
  constructor
  · have ht : ∀ᶠ L in atTop, 0 < E L ∧ E L ≤ barrier b L (a 0/2) 1 := by
      filter_upwards [eventually_gt_atTop 0] with L hL
      obtain ⟨z,hz,hz',hd⟩ := hE L hL
      have hu := hs b c L hb hc hL z hz hd 1 (right_mem_Icc.mpr zero_le_one)
      rw [← hz']
      exact ⟨hu.1.1,hu.2.1⟩
    have hv : Tendsto E atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (barrier_tends b (half_pos he.positive_rate)) (ht.mono fun _ h => h.1.le)
        (ht.mono fun _ h => h.2),ht.mono fun _ h => h.1⟩
    exact hv.comp (length_tends hc.1)
  intro x hx
  obtain ⟨hL,h₀,h₁⟩ := profile_ends hx
  obtain ⟨z,hz,hz',hd⟩ := hE _ hL
  refine ⟨lift k c (log (c/x)) z,by rw [lift,h₀,hz],by rw [lift,h₁,hz'],?_⟩
  intro t ht
  obtain ⟨_,_,hu,hx',hy',_,hw⟩ := hs b c _ hb hc hL z hz hd t ht
  exact ⟨hu,hx',hy',hw⟩

end Plane.Foliate.Circuit.Hyper
