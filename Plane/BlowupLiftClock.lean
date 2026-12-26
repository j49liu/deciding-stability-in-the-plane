import Plane.BlowupLiftChain

/-! # The original time cannot have a finite endpoint at a zero

For an arc with multiplier a(t) > 0, the logarithm of squared radius
drops by at most twice the local Lipschitz constant times the elapsed
original time. It tends to negative infinity along the arc.
-/
noncomputable section
namespace Plane.BlowupLift
open Filter Set Topology

variable {z : ℝ → ℂ} {F : ℂ → ℂ} {a T : ℝ → ℝ}

private theorem log_bound {K b : ℝ} {x y : ℂ} (hx : x ≠ 0) (hb : 0 < b)
    (hy : ‖y‖ ≤ K * ‖x‖) :
    0 ≤ 2 * inner ℝ x (b • y) / ‖x‖^2 + (2*K) * b := by
  have hh := (abs_real_inner_le_norm x (b • y))
  rw [norm_smul,Real.norm_of_nonneg hb.le] at hh
  have hu := (abs_le.mp hh).1
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hb.le) (norm_nonneg x)
  rw [← neg_le_iff_add_nonneg',← neg_div,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))]
  linarith

theorem Arc.unbounded (h : Arc F z a) (hz : F 0 = 0) (ha : ∀ᶠ t in atTop, 0 < a t)
    (hd : ∀ᶠ t in atTop, HasDerivAt T (a t) t)
    (hm : Monotone T) : Tendsto T atTop atTop := by
  obtain ⟨K,S,hS,hK⟩ := (h.analytic.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨r,hr⟩ := eventually_atTop.mp (h.regular.and (ha.and (hd.and (h.limit.eventually_mem hS))))
  let f (t : ℝ) := Real.log (‖z t‖^2) + (2*K:ℝ) * T t
  let d (t : ℝ) := 2 * inner ℝ (z t) (a t • F (z t)) / ‖z t‖^2 + (2*K:ℝ)*a t
  have hh (t : ℝ) (ht : r ≤ t) : HasDerivAt f (d t) t ∧ 0 ≤ d t := by
    obtain ⟨⟨h₁,_,_,h₂⟩,h₃,h₄,h₅⟩ := hr t ht
    refine ⟨(h₂.norm_sq.log (pow_ne_zero _ (norm_ne_zero_iff.mpr h₁))).add
      (h₄.const_mul (2*K:ℝ)),log_bound h₁ h₃ ?_⟩
    simpa [hz] using (lipschitzOnWith_iff_norm_sub_le.mp hK h₅ (mem_of_mem_nhds hS))
  have hf : MonotoneOn f (Ici r) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t ht => (hh t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hh t (interior_subset ht)).1.hasDerivWithinAt)
      (fun t ht => (hh t (interior_subset ht)).2)
  have hv : Tendsto (fun t => ‖z t‖^2) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.limit.norm.pow 2,?_⟩
    exact h.regular.mono fun _ h => sq_pos_of_pos (norm_pos_iff.mpr h.1)
  apply hm.tendsto_atTop_atTop
  intro M
  obtain ⟨t,ht,hl⟩ := ((eventually_ge_atTop r).and
    ((Real.tendsto_log_nhdsGT_zero.comp hv).eventually_lt_atBot (f r - 2*K*M))).exists
  have hle : f r ≤ f t := hf (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  refine ⟨t,le_of_not_gt fun h => ?_⟩
  have hu := mul_le_mul_of_nonneg_left h.le (show 0 ≤ (2*K:ℝ) by positivity)
  change Real.log (‖z t‖^2) < _ at hl
  unfold f at hl hle
  linarith

theorem Arc.retime (h : Arc F z a) (hz : F 0 = 0) (ha : ∀ᶠ t in atTop, 0 < a t) :
    ∃ S : ℝ → ℝ, Tendsto S atTop atTop ∧ Arc F (z ∘ S) (fun _ => 1) := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp (h.regular.and ha)
  let v (t : ℝ) := a (max r t)
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t =>
    (hr _ (le_max_left r t)).1.2.2.1.comp (continuousAt_const.max continuousAt_id)
  have hp (t : ℝ) : 0 < v t := (hr _ (le_max_left r t)).2
  let T (t : ℝ) := ∫ u in (0:ℝ)..t, v u
  have hT (t : ℝ) : HasStrictDerivAt T (v t) t := hv.integral_hasStrictDerivAt 0 t
  have hm : StrictMono T := strictMono_of_deriv_pos fun t => by
    rw [(hT t).hasDerivAt.deriv]
    exact hp t
  have hd : ∀ᶠ t in atTop, HasDerivAt T (a t) t := by
    filter_upwards [eventually_ge_atTop r] with t ht
    simpa [v,max_eq_right ht] using (hT t).hasDerivAt
  have hu := h.unbounded hz ha hd hm.monotone
  let S := Function.invFun T
  have hi (t : ℝ) : S (T t) = t := Function.leftInverse_invFun hm.injective t
  have hs (t : ℝ) : HasDerivAt S (v t)⁻¹ (T t) :=
    ((hT t).to_local_left_inverse (hp t).ne' (Eventually.of_forall hi)).hasDerivAt
  have hc : Continuous T := continuous_iff_continuousAt.mpr fun t =>
    (hT t).hasDerivAt.continuousAt
  have he (x : ℝ) : ∀ᶠ t in atTop, ∃ u ≥ x, T u = t := by
    filter_upwards [eventually_ge_atTop (T x)] with t ht
    obtain ⟨y,hy,hy'⟩ := ((eventually_ge_atTop x).and (hu.eventually (eventually_ge_atTop t))).exists
    obtain ⟨u,hu',he'⟩ := intermediate_value_Icc hy hc.continuousOn (show t ∈ _ from ⟨ht,hy'⟩)
    exact ⟨u,hu'.1,he'⟩
  have hS : Tendsto S atTop atTop := tendsto_atTop.2 fun x =>
    (he x).mono (by rintro _ ⟨u,hu,rfl⟩; rwa [hi])
  refine ⟨S,hS,h.analytic,h.limit.comp hS,?_⟩
  filter_upwards [he r] with t ht
  obtain ⟨u,hu,rfl⟩ := ht
  obtain ⟨⟨hn,hne,_,hd⟩,_⟩ := hr u hu
  have hh : HasDerivAt z (a u • F (z u)) (S (T u)) := by rwa [hi]
  refine ⟨by simpa [hi],one_ne_zero,continuousAt_const,?_⟩
  simpa only [Function.comp_apply,hi,v,max_eq_right hu,inv_smul_smul₀ hne,one_smul] using
    hh.scomp (T u) (hs u)

end Plane.BlowupLift
