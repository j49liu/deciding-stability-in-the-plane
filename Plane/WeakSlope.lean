import Plane.WeakAdditive

/-! # Logarithmic slope and inverse clock change -/
noncomputable section
namespace Plane.Weak
open Filter Topology Real

variable {k : ℕ} {γ : ℝ} {M f : P → ℝ} {e : OpenPartialHomeomorph P P}

theorem slope_pos (hk : 0 < k) (hM : AnalyticAt ℝ M 0) (γ : ℝ) :
    ∀ᶠ w in 𝓝 (0:P), 0 < w.1 → 0 < slope k γ M w := by
  let S (w : P) := 1 + w.1^k * (γ + w.1 * M w)
  have hs : ContinuousAt S 0 :=
    continuousAt_const.add ((continuousAt_fst.pow _).mul
      (continuousAt_const.add (continuousAt_fst.mul hM.continuousAt)))
  have hz : 0 < S 0 := by simp [S,zero_pow hk.ne']
  filter_upwards [hs.eventually (lt_mem_nhds hz)] with w hw hx
  apply pos_of_mul_pos_right _ (pow_nonneg hx.le k)
  rw [slope,pole,add_assoc,mul_add,mul_inv_cancel₀ (pow_ne_zero _ hx.ne')]
  exact hw

theorem Additive.log_slope (h : Additive f k γ M e) :
    ∀ᶠ z in 𝓝 (0:P), 0 < z.1 → 0 < z.2 →
      let Y := fun u => log (e u).2
      let V := fun u => log (pole k (e u).1)
      fderiv ℝ Y z (field f z) = -1 ∧ fderiv ℝ V z (field f z) < 0 ∧
        fderiv ℝ Y z (field f z) / fderiv ℝ V z (field f z) = slope k γ M (e z) := by
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by
    simpa only [h.origin] using h.analytic.continuousAt.tendsto
  filter_upwards [h.velocity,h.analytic.eventually_analyticAt,
    ht.eventually (slope_pos h.order h.remainder γ)] with z hv ha hs hx hy
  have h₁ := (h.positive z).mpr hx
  have h₂ : 0 < (e z).2 := (h.height z).symm ▸ hy
  obtain ⟨h₃,h₄⟩ := hv hx
  have hY := (hasDerivAt_log h₂.ne').comp_hasFDerivAt z ha.differentiableAt.hasFDerivAt.snd
  have hV := ((hasDerivAt_log h₁.ne').comp_hasFDerivAt z
    ha.differentiableAt.hasFDerivAt.fst).const_smul (-(k:ℝ))
  have he : (fun u => log (pole k (e u).1)) = -(k:ℝ) • (fun u => log (e u).1) := by
    funext u
    simp [pole,log_inv,log_pow]
  dsimp only
  rw [he]
  simp only [Function.comp_def] at hY hV
  rw [hY.fderiv,hV.fderiv]
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
  change (e z).2⁻¹ * (fderiv ℝ e z (field f z)).2 = _ ∧
    -(k:ℝ) * ((e z).1⁻¹ * (fderiv ℝ e z (field f z)).1) < 0 ∧
    ((e z).2⁻¹ * (fderiv ℝ e z (field f z)).2) /
      (-(k:ℝ) * ((e z).1⁻¹ * (fderiv ℝ e z (field f z)).1)) = _
  rw [h₄,mul_neg,inv_mul_cancel₀ h₂.ne']
  have hn : -(k:ℝ) * ((e z).1⁻¹ * (fderiv ℝ e z (field f z)).1) * slope k γ M (e z) = -1 := by
    field_simp
    linear_combination -h₃
  have hneg := neg_of_mul_neg_left (hn.trans_lt (by norm_num)) (hs h₁).le
  exact ⟨rfl,hneg,(div_eq_iff hneg.ne).mpr (by rw [mul_comm,hn])⟩

def motion (k : ℕ) (γ : ℝ) (M : P → ℝ) (w : P) : P :=
  (w.1 / (k:ℝ),-slope k γ M w * w.2)

theorem Additive.inverse_push (h : Additive f k γ M e) :
    ∀ᶠ w in 𝓝 (0:P), 0 < w.1 →
      fderiv ℝ e.symm w (motion k γ M w) = slope k γ M w • field f (e.symm w) := by
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [h.inverse_origin] using h.inverse.continuousAt.tendsto
  have hh : ∀ᶠ z in 𝓝 (0:P), e.symm (e z) = z :=
    (e.open_source.eventually_mem h.source).mono fun _ hz => e.left_inv hz
  have hu : (0:P) ∈ e.target := h.origin ▸ e.map_source h.source
  filter_upwards [ht.eventually h.velocity,ht.eventually hh.eventually_nhds,
    ht.eventually h.analytic.eventually_analyticAt,h.inverse.eventually_analyticAt,
    e.open_target.eventually_mem hu] with w hp hlocal h₁ h₂ hw hx
  have hd : DifferentiableAt ℝ e.symm (e (e.symm w)) := by
    rw [e.right_inv hw]
    exact h₂.differentiableAt
  have hi : e.symm ∘ e =ᶠ[𝓝 (e.symm w)] id := hlocal
  have hv := congrArg (fun L : P →L[ℝ] P => L (field f (e.symm w))) (hi.fderiv_eq (𝕜 := ℝ))
  simp only [fderiv_comp _ hd h₁.differentiableAt,ContinuousLinearMap.comp_apply,
    e.right_inv hw,fderiv_id,ContinuousLinearMap.id_apply] at hv
  have hy : 0 < (e.symm w).1 := (h.positive _).mp (by rwa [e.right_inv hw])
  obtain ⟨hx',hy'⟩ := hp hy
  rw [e.right_inv hw] at hx' hy'
  have hm : motion k γ M w = slope k γ M w • fderiv ℝ e (e.symm w) (field f (e.symm w)) := by
    apply Prod.ext
    · change w.1 / (k:ℝ) = slope k γ M w * (fderiv ℝ e (e.symm w) (field f (e.symm w))).1
      apply (div_eq_iff (Nat.cast_ne_zero.mpr h.order.ne')).mpr
      linear_combination -hx'
    change -slope k γ M w * w.2 = slope k γ M w * (fderiv ℝ e (e.symm w) (field f (e.symm w))).2
    rw [hy',mul_neg,neg_mul]
  rw [hm,map_smul,hv]

end Plane.Weak
