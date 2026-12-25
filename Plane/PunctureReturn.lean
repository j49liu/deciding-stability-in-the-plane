import Plane.PunctureOrbit

/-!
# Double contact of the time map at a stationary radius

The initial radius varies. We control motion up to a fixed time by
two moving barriers. The mean value theorem then identifies the leading
quadratic coefficient without differentiating the flow in its initial data.
-/

noncomputable section
namespace Plane.Puncture
open Set Filter Topology Radial Interpolation

variable {f : ℝ → ℝ} {r T : ℝ} {X : ℝ → ℝ → ℝ}

theorem quadratic (hc : ContDiff ℝ 2 f) (hr : f r = 0) (hd : deriv f r = 0) :
    Tendsto (fun x => f x/(x-r)^2) (𝓝[≠] r) (𝓝 (deriv (deriv f) r / 2)) := by
  have hf := hc.differentiable (by norm_num)
  have hh : ContDiff ℝ (1+1) f := hc
  have h' := hh.deriv'.differentiable (by norm_num)
  have hs := hasDerivAt_iff_tendsto_slope.mp (h' r).hasDerivAt
  have hg (x : ℝ) : HasDerivAt (fun t => (t-r)^2) (2*(x-r)) x := by
    simpa using ((hasDerivAt_id' x).sub_const r).fun_pow 2
  apply HasDerivAt.lhopital_zero_nhdsNE
    (f' := deriv f) (g' := fun t => 2*(t-r))
    (.of_forall fun x => (hf _).hasDerivAt) (.of_forall hg)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx)
  · simpa [hr] using hc.continuous.continuousWithinAt (s := {r}ᶜ) (x := r) |>.tendsto
  · simpa using (hg r).continuousAt.continuousWithinAt (s := {r}ᶜ) |>.tendsto
  · refine (hs.div_const 2).congr' (.of_forall fun x => ?_)
    rw [slope_def_field,hd,sub_zero,div_div,mul_comm (x-r)]

theorem ratio (hr : f r = 0) (hd : HasDerivAt f 0 r) (hT : 0 < T)
    (h : ∀ x, Scalar.Trajectory f x (X x)) (τ : ℝ → ℝ) (ht : ∀ x, τ x ∈ Icc 0 T) :
    Tendsto (fun x => (X x (τ x)-r)/(x-r)) (𝓝[≠] r) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let c := min 1 (ε/2)/T
  have hc : 0 < c := by unfold c; positivity
  have hcT : c*T ≤ 1 ∧ c*T < ε := by
    unfold c
    rw [div_mul_cancel₀ _ hT.ne']
    exact ⟨min_le_left _ _,lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hd) (c/2) (half_pos hc)
  refine ⟨δ/2,half_pos hδ,fun x hx hx' => ?_⟩
  have hn : x-r ≠ 0 := sub_ne_zero.mpr hx
  rw [Real.dist_eq] at hx'
  let v := c*|x-r|
  have hv : 0 < v := by unfold v; positivity
  have hvt (s : ℝ) (hs : s ≤ T) : v*s ≤ |x-r| := by
    unfold v
    nlinarith [mul_le_mul_of_nonneg_left hs hc.le,
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hs hc.le).trans hcT.1) (abs_nonneg (x-r))]
  have hb' (y : ℝ) (hy : |y-x| ≤ |x-r|) : |f y| < v := by
    have hm : |y-r| ≤ 2*|x-r| := by linarith [abs_sub_le y x r]
    by_cases he : y = r
    · simpa [he,hr] using hv
    have hg := hb he (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq,sub_zero,slope_def_field,hr,sub_zero,abs_div,
      div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))] at hg
    unfold v
    nlinarith
  have hs (s : ℝ) (hs : s ∈ Ico 0 T) :=
    ((h x).2 s hs.1).mono (Ici_subset_Ici.mpr hs.1)
  have h₁ := image_le_of_deriv_right_lt_deriv_boundary
    (f' := fun s => f (X x s)) (B := fun s => x+v*s) (B' := fun _ => v)
    ((h x).2.continuousOn.mono Icc_subset_Ici_self) hs
    (by simp [(h x).1]) (fun s => by simpa using ((hasDerivAt_id' s).const_mul v).const_add x)
    (fun s hs he => (le_abs_self _).trans_lt (hb' _ (by
      rw [he,add_sub_cancel_left,abs_of_nonneg (mul_nonneg hv.le hs.1)]; exact hvt _ hs.2.le))) (ht x)
  have h₂ := image_le_of_deriv_right_lt_deriv_boundary
    (f' := fun s => -f (X x s)) (B := fun s => -x+v*s) (B' := fun _ => v)
    ((h x).2.continuousOn.mono Icc_subset_Ici_self).neg (fun s h' => (hs s h').neg)
    (by simp [(h x).1]) (fun s => by simpa using ((hasDerivAt_id' s).const_mul v).const_add (-x))
    (fun s hs he => by
      change -X x s = -x+v*s at he
      exact (neg_le_abs _).trans_lt (hb' _ (by
        rw [show X x s-x = -(v*s) by linarith,abs_neg,abs_of_nonneg (mul_nonneg hv.le hs.1)]
        exact hvt _ hs.2.le))) (ht x)
  change -X x (τ x) ≤ -x+v*τ x at h₂
  rw [Real.dist_eq,show (X x (τ x)-r)/(x-r)-1 = (X x (τ x)-x)/(x-r) by field_simp; ring,
    abs_div,div_lt_iff₀ (abs_pos.mpr hn)]
  calc
    _ ≤ v*τ x := abs_le.mpr ⟨by linarith,by linarith⟩
    _ ≤ v*T := mul_le_mul_of_nonneg_left (ht x).2 hv.le
    _ < _ := by unfold v; linarith [mul_lt_mul_of_pos_right hcT.2 (abs_pos.mpr hn)]


theorem displacement (hc : ContDiff ℝ 2 f) (hr : f r = 0) (hd : deriv f r = 0)
    (hT : 0 < T) (h : ∀ x, Scalar.Trajectory f x (X x)) :
    Tendsto (fun x => (X x T - x)/(x-r)^2) (𝓝[≠] r)
      (𝓝 (T * (deriv (deriv f) r / 2))) := by
  have hmv (x : ℝ) : ∃ t ∈ Ioo 0 T, f (X x t) = (X x T-x)/T := by
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (X x) (fun s => f (X x s)) hT
      ((h x).2.continuousOn.mono Icc_subset_Ici_self)
      (fun s hs => ((h x).2 s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    exact ⟨t,ht,by simpa [(h x).1] using he⟩
  choose τ ht he using hmv
  let y (x : ℝ) := X x (τ x)
  have hd' : HasDerivAt f 0 r := hd ▸ (hc.differentiable (by norm_num) r).hasDerivAt
  have h₁ : Tendsto (fun x => (y x - r)/(x-r)) (𝓝[≠] r) (𝓝 1) :=
    ratio hr hd' hT h τ (fun x => Ioo_subset_Icc_self (ht x))
  have h₂ : Tendsto y (𝓝[≠] r) (𝓝[≠] r) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hi : Tendsto (fun x : ℝ => x) (𝓝[≠] r) (𝓝 r) := nhdsWithin_le_nhds
      have hf := (h₁.mul (hi.sub_const r)).add_const r
      rw [sub_self,mul_zero,zero_add] at hf
      refine hf.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx),sub_add_cancel]
    · filter_upwards [h₁.eventually (lt_mem_nhds zero_lt_one)] with x hx
      change y x ≠ r
      intro hbad
      simp [hbad] at hx
  have hh := (((quadratic hc hr hd).comp h₂).mul (h₁.pow 2)).const_mul T
  rw [one_pow,mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [h₂.eventually self_mem_nhdsWithin,self_mem_nhdsWithin] with x hx hx'
  have hn := sub_ne_zero.mpr (show y x ≠ r from hx)
  have hn' := sub_ne_zero.mpr (show x ≠ r from hx')
  change T * (f (y x)/(y x-r)^2 * ((y x-r)/(x-r))^2) = _
  rw [show f (y x) = (X x T-x)/T from he x]
  field_simp

variable {R : ℕ → ℕ → Prop} (w : Schedule R) (e : ℕ)

theorem return_double {A : ℝ → ℝ} (ha : A = flat w e ∨ A = -flat w e)
    (hr : 0 < r) (hz : flat w e (r^2) = 0) :
    ∃ (γ : ℝ → ℝ → ℝ) (c : ℝ), c ≠ 0 ∧
      (∀ x : ℝ, ODE.Solves (field A) x (fun t => (γ x t:ℂ)*Complex.exp (t*Complex.I))) ∧
      γ r (2*Real.pi) = r ∧
      Tendsto (fun x => (γ x (2*Real.pi) - x)/(x-r)^2) (𝓝[≠] r) (𝓝 c) := by
  have hs : ContDiff ℝ 2 A := by
    have hi : ContDiff ℝ 2 (flat w e) := (extension_smooth w e).1.of_le (by simp)
    rcases ha with rfl|rfl
    · exact hi
    · exact hi.neg
  have hl : ContDiff ℝ 2 (line A) := (hs.comp (contDiff_id.pow 2)).mul contDiff_id
  have hc : ContDiff ℝ 1 A := hs.of_le (by norm_num)
  have h₀ : line A r = 0 := by rcases ha with rfl|rfl <;> simp [line,hz]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := line_double w e hr hz
  have hd : deriv (line A) r = 0 ∧ deriv (deriv (line A)) r ≠ 0 := by
    rcases ha with rfl|rfl
    · exact ⟨h₁,h₂.ne'⟩
    · exact ⟨h₃,h₄.ne⟩
  have ht (x : ℝ) : ∃ γ, Scalar.Trajectory (line A) x γ := by
    have hg : ∃ Z, Z 0 = (x:ℂ) ∧ IsIntegralCurve Z (fun _ => field A) := by
      rcases ha with rfl|rfl
      · exact (complete w e x).1
      · exact (complete w e x).2
    obtain ⟨Z,hZ,hZ'⟩ := hg
    obtain ⟨γ,hγ,_⟩ := Radial.project hc (X := Z) (x := x)
      ⟨hZ,fun t _ => (hZ' t).hasDerivWithinAt⟩
    exact ⟨γ,hγ⟩
  choose γ hγ using ht
  have hsol (x : ℝ) : ODE.Solves (field A) x (fun t => (γ x t:ℂ)*Complex.exp (t*Complex.I)) := by
    simpa +unfoldPartialApp [spin] using lift (norm_one (α := ℂ)) (hγ x)
  refine ⟨γ,_,mul_ne_zero Real.two_pi_pos.ne' (div_ne_zero hd.2 two_ne_zero),hsol,?_,
    displacement hl h₀ hd.1 Real.two_pi_pos hγ⟩
  have hconst : ODE.Solves (field A) r (fun t => (r:ℂ)*Complex.exp (t*Complex.I)) := by
    simpa +unfoldPartialApp [spin] using lift (norm_one (α := ℂ)) (Scalar.constant_trajectory h₀)
  simpa [Complex.exp_two_pi_mul_I] using
    (hsol r).unique hconst (regular hc).locallyLipschitz Real.two_pi_pos.le

/-- The norm in the planar solution has the same quadratic coefficient
as the signed amplitude. The assertion is independent of solution choice. -/
theorem norm_displacement {A : ℝ → ℝ} (ha : A = flat w e ∨ A = -flat w e)
    (hr : 0 < r) (hz : flat w e (r^2) = 0) {Z : ℝ → ℝ → ℂ}
    (h : ∀ x : ℝ, ODE.Solves (field A) x (Z x)) :
    ‖Z r (2*Real.pi)‖ = r ∧ ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun x => (‖Z x (2*Real.pi)‖ - x)/(x-r)^2) (𝓝[≠] r) (𝓝 c) := by
  obtain ⟨γ,c,hc,hs,h₀,hl⟩ := return_double w e ha hr hz
  have hh : ContDiff ℝ 1 A := by
    rcases ha with rfl|rfl
    · exact c1 w e
    · exact (c1 w e).neg
  have he (x : ℝ) : ‖Z x (2*Real.pi)‖ = |γ x (2*Real.pi)| := by
    rw [(h x).unique (hs x) (regular hh).locallyLipschitz Real.two_pi_pos.le]
    simp [Complex.exp_two_pi_mul_I]
  refine ⟨by rw [he,h₀,abs_of_pos hr],c,hc,hl.congr' ?_⟩
  have hγ : Tendsto (fun x => γ x (2*Real.pi)) (𝓝[≠] r) (𝓝 r) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[≠] r) (𝓝 r) := nhdsWithin_le_nhds
    have hb := (hl.mul ((hi.sub_const r).pow 2)).add hi
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hb
    refine hb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hx)),sub_add_cancel]
  filter_upwards [hγ.eventually (lt_mem_nhds hr)] with x hx
  rw [he,abs_of_pos (Set.mem_Ioi.mp hx)]

end Plane.Puncture
