import Plane.WindingPath

/-! # The turning of a periodic trajectory

Average tangent vectors over variable time intervals. They interpolate
continuously between the tangent and a secant divided by half a period.
The latter changes sign after half a period, so it admits no closed log.
-/
noncomputable section
namespace Plane.Winding
open Set Complex
variable {T : ℝ} {γ V : ℝ → ℂ}

theorem antipodal (ht : 0 < T)
    (ha : ∀ t ∈ Icc 0 (T/2), γ (t + T/2) = -γ t) : ¬ Null T γ := by
  rintro ⟨L,hc,he,hE⟩
  have hm := half_pos ht
  have hs (t : ℝ) (h : t ∈ Icc 0 (T/2)) : t + T/2 ∈ Icc 0 T :=
    ⟨add_nonneg h.1 hm.le,by linarith [h.2]⟩
  have hr (t : ℝ) (h : t ∈ Icc 0 (T/2)) : t ∈ Icc 0 T :=
    ⟨h.1,h.2.trans (half_lt_self ht).le⟩
  have hn : exp (L (T/2) - L 0) = -1 := by
    rw [exp_sub,div_eq_iff (exp_ne_zero _),neg_one_mul,
      hE _ ⟨hm.le,(half_lt_self ht).le⟩,hE _ (left_mem_Icc.mpr ht.le)]
    simpa using ha 0 (left_mem_Icc.mpr hm.le)
  have hx := unique hm.le (γ := fun t => L (t + T/2))
    (δ := fun t => L t + (L (T/2) - L 0))
    (hc.comp (continuous_id.add continuous_const).continuousOn hs)
    ((hc.mono (Icc_subset_Icc_right (half_lt_self ht).le)).add continuousOn_const) (by simp) (by
      intro t h
      rw [exp_add,hn,hE _ (hs _ h),hE _ (hr _ h),ha t h,mul_neg_one])
  rw [add_halves,← he] at hx
  have h : L (T/2) - L 0 = 0 := by linear_combination (-1/2:ℂ) * hx
  norm_num [h] at hn

def avg (V : ℝ → ℂ) (p : ℝ × ℝ) :=
  ∫ r : ℝ in 0..1, V (max (p.1 + r*p.2) 0)

theorem avg_cont (hc : ContinuousOn V (Ici 0)) : Continuous (avg V) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hc.comp_continuous (f := fun p : (ℝ × ℝ) × ℝ =>
    max (p.1.1 + p.2*p.1.2) 0) (by fun_prop) (fun p => mem_Ici.mpr (le_max_right _ _))

theorem avg_zero {t : ℝ} (ht : 0 ≤ t) : avg V (t,0) = V t := by
  simp [avg,max_eq_left ht,intervalIntegral.integral_const]

theorem avg_secant (hc : ContinuousOn V (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivAt γ (V t) t) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    u • avg V (t,u) = γ (t+u) - γ t := by
  have hs (r : ℝ) (h : r ∈ uIcc (0:ℝ) 1) : 0 ≤ t+r*u :=
    add_nonneg ht (mul_nonneg ((uIcc_of_le (zero_le_one (α := ℝ))) ▸ h : r ∈ Icc (0:ℝ) 1).1 hu)
  have hi : ContinuousOn (fun r => u • V (t + r*u)) (uIcc (0:ℝ) 1) :=
    (continuousOn_const (c := u)).smul (hc.comp (by fun_prop : Continuous (fun r => t + r*u)).continuousOn hs)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => γ (t+r*u)) (f' := fun r => u • V (t+r*u))
    (a := 0) (b := 1) (by
      intro r hr
      simpa [Function.comp_def] using (hd _ (hs r hr)).scomp r
        (((hasDerivAt_id' r).mul_const u).const_add t)) hi.intervalIntegrable
  unfold avg
  rw [← intervalIntegral.integral_smul]
  refine (intervalIntegral.integral_congr (g := fun r => u • V (t+r*u)) ?_).trans
    (by simpa using he)
  intro r h
  simp only [max_eq_left (hs _ h)]

end Plane.Winding
