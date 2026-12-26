import Plane.NestedDefs
import Plane.WindingSeparate
import Plane.Slit

/-! # A transverse first return winds around the origin -/
noncomputable section
namespace Plane.Return
open Filter Topology Set Winding Slit
open scoped ComplexConjugate
variable {T : ℝ} {γ : ℝ → ℂ}

/-- A nonzero derivative of the normal coordinate, equal at both ends,
forces a closed logarithm to meet the ray at an interior time. -/
theorem transverse_not_null {r : ℝ} {v : ℂ} {d : ℝ}
    (ht : 0 < T) (hr : 0 < r) (hv : ‖v‖ = 1)
    (h₀ : γ 0 = pt v r) (hT : γ T = pt v r)
    (hd : d ≠ 0) (h₁ : HasDerivAt (fun t => side v (γ t)) d 0)
    (h₂ : HasDerivAt (fun t => side v (γ t)) d T)
    (hmiss : ∀ t ∈ Ioo 0 T, ∀ x > 0, γ t ≠ pt v x) : ¬ Null T γ := by
  rintro ⟨L,hL,hclose,hγ⟩
  let θ (t : ℝ) := (L t - L 0).im
  have hc : ContinuousOn θ (Icc 0 T) :=
    Complex.continuous_im.comp_continuousOn (hL.sub continuousOn_const)
  have hp (t) (h : t ∈ Icc 0 T) : γ t = Complex.exp (L t - L 0) * pt v r := by
    rw [Complex.exp_sub,← h₀,← hγ 0 (left_mem_Icc.mpr ht.le),div_mul_cancel₀ _
      (Complex.exp_ne_zero _),hγ t h]
  have hn (t) (h : t ∈ Ioo 0 T) : θ t ≠ 0 := by
    intro he
    have hreal : L t - L 0 = (((L t - L 0).re : ℝ) : ℂ) := Complex.ext rfl he
    apply hmiss t h (Real.exp (L t - L 0).re * r) (by positivity)
    rw [hp t (Ioo_subset_Icc_self h),hreal,← Complex.ofReal_exp]
    simp only [pt,Complex.ofReal_mul,Complex.ofReal_re,mul_assoc]
  let ψ (t : ℝ) := side v (γ t) * d
  have hs (t) (h : t ∈ Ioo 0 T) (hs : θ t ∈ Ioo (-Real.pi) Real.pi) :
      0 < ψ t * (θ t * d) := by
    have he : side v (γ t) = Real.exp (L t - L 0).re * Real.sin (θ t) * r := by
      rw [side,hp t (Ioo_subset_Icc_self h),pt,mul_assoc,mul_assoc,Complex.mul_conj,
        Complex.normSq_eq_norm_sq,hv]
      simp [θ,Complex.exp_im]
    have hs' : 0 < Real.sin (θ t) * θ t := by
      rcases (hn t h).lt_or_gt with hl|hl
      · exact mul_pos_of_neg_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt hl hs.1) hl
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hl hs.2) hl
    unfold ψ
    rw [he]
    convert (mul_pos (mul_pos (Real.exp_pos (L t - L 0).re) hr)
      (mul_pos hs' (sq_pos_of_ne_zero hd))) using 1
    ring
  have hz : ψ 0 = 0 := by simp [ψ,h₀,(coordinates hv r).2]
  have hz' : ψ T = 0 := by simp [ψ,hT,(coordinates hv r).2]
  have hpos : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 T ∧ 0 < θ t * d := by
    have hl : Tendsto θ (𝓝[>] 0) (𝓝 0) := by
      simpa [θ] using (hc 0 (left_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT ht) |>.tendsto
    have hψ : HasDerivAt ψ (d*d) 0 := h₁.mul_const d
    filter_upwards [Ioo_mem_nhdsGT ht, hl.eventually (Ioo_mem_nhds
      (neg_neg_of_pos Real.pi_pos) Real.pi_pos),
      (hψ.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually
        (lt_mem_nhds (mul_self_pos.mpr hd))] with t h ht' hp'
    rw [slope_def_field,hz,sub_zero,sub_zero,lt_div_iff₀ h.1,zero_mul] at hp'
    exact ⟨h,pos_of_mul_pos_right (hs t h ht') hp'.le⟩
  have hneg : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T ∧ θ t * d < 0 := by
    have hl : Tendsto θ (𝓝[<] T) (𝓝 0) := by
      simpa [θ,hclose] using (hc T (right_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLT ht) |>.tendsto
    have hψ : HasDerivAt ψ (d*d) T := h₂.mul_const d
    filter_upwards [Ioo_mem_nhdsLT ht,hl.eventually (Ioo_mem_nhds
      (neg_neg_of_pos Real.pi_pos) Real.pi_pos),
      (hψ.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)).eventually
        (lt_mem_nhds (mul_self_pos.mpr hd))] with t h ht' hp'
    rw [slope_def_field,hz',sub_zero,lt_div_iff_of_neg (sub_neg.mpr h.2),zero_mul] at hp'
    exact ⟨h,lt_of_not_ge (fun h' => (hs t h ht').not_ge (mul_nonpos_of_nonpos_of_nonneg hp'.le h'))⟩
  obtain ⟨u,hu,hu'⟩ := hneg.exists
  obtain ⟨w,hw,hw'⟩ := hpos.exists
  obtain ⟨t,h,h'⟩ := isPreconnected_Ioo.intermediate_value hu hw
    ((hc.mono Ioo_subset_Icc_self).mul (continuousOn_const (c := d))) ⟨hu'.le,hw'.le⟩
  exact (mul_ne_zero (hn t h) hd) h'

/-- A closed curve with nonzero winding lies between the origin and any
point farther away than all points of the curve. -/
theorem inside_bounded_of_not_null {A : Set ℂ} (hA : 0 ∉ A) (ht : 0 ≤ T)
    (hc : ContinuousOn γ (Icc 0 T)) (he : γ 0 = γ T)
    (hm : MapsTo γ (Icc 0 T) A) (hn : ¬ Null T γ) : Bornology.IsBounded (inside A) := by
  classical
  let p (z : ℂ) := decide (Null T (fun t => γ t - z))
  have hp : ContinuousOn p (inside A) := by
    intro x hx
    have hx' : x ∉ γ '' Icc 0 T := fun h => connectedComponentIn_subset Aᶜ 0 hx
      (hm.image_subset h)
    refine ContinuousAt.continuousWithinAt
      ((continuousAt_const (y := p x)).congr_of_eventuallyEq ?_)
    filter_upwards [local_sign ht hc he hx'] with y hy
    simp only [p,hy]
  have hz : 0 ∈ inside A := mem_connectedComponentIn hA
  obtain ⟨R,hR⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.subset_closedBall 0
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨R,?_⟩
  intro z hz'
  simp only [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  have hout : Null T (fun t => γ t - z) :=
    outside ht hc he (fun t h' => lt_of_le_of_lt
      (by simpa using hR (mem_image_of_mem γ h')) h)
  have hx := isPreconnected_connectedComponentIn.constant hp hz hz'
  simp [p,hn,hout] at hx

end Plane.Return
