import Plane.Return

/-!
# Signs on a marked sector and the strip equation

At a regular transverse mark the equation of the outgoing leaf has
the form y' = q(x) + p(x)y along the leaf. An integrating factor and
the mean value theorem avoid any assumption on the order of contact.
-/

namespace Plane.Return.Sector
open Set Filter Topology Real MeasureTheory

variable {p q y : ℝ → ℝ} {a x : ℝ}

theorem leaf (hp : ContinuousOn p (Ioo (-a) a)) (hy : ContinuousOn y (Icc 0 a))
    (h0 : y 0 = 0) (hd : ∀ t ∈ Ioo 0 a, HasDerivAt y (q t+p t*y t) t)
    (hx : x ∈ Ioo 0 a) :
    ∃ t ∈ Ioo 0 x, ∃ A > (0:ℝ), y x = A * q t := by
  let F := fun t => ∫ u in (0:ℝ)..t, p u
  have hin : Icc 0 x ⊆ Ioo (-a) a := by
    intro z hz
    exact ⟨by linarith [hx.1,hx.2,hz.1],hz.2.trans_lt hx.2⟩
  have hF (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt F (p t) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact hp.mono ((Icc_subset_Icc_right ht.2).trans hin)
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hp _ (hin ht)
    · exact hp.continuousAt (isOpen_Ioo.mem_nhds (hin ht))
  let g t := y t * Real.exp (-F t)
  have hg : ContinuousOn g (Icc 0 x) :=
    (hy.mono (Icc_subset_Icc_right hx.2.le)).mul
      (Real.continuous_exp.comp_continuousOn ((show ContinuousOn F (Icc 0 x) from fun t ht =>
        (hF t ht).continuousAt.continuousWithinAt).neg))
  have hdg (t : ℝ) (ht : t ∈ Ioo 0 x) : HasDerivAt g (q t * Real.exp (-F t)) t := by
    have h := (hd t ⟨ht.1,ht.2.trans hx.2⟩).mul (hF t (Ioo_subset_Icc_self ht)).neg.exp
    convert! h using 1
    simp only [Pi.neg_apply]
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g _ hx.1 hg hdg
  change q t * _ = (y x * Real.exp (-F x) - y 0 * Real.exp (-F 0)) / _ at he
  rw [h0,zero_mul,sub_zero,sub_zero,eq_div_iff hx.1.ne'] at he
  refine ⟨t,ht,x * Real.exp (-F t) / Real.exp (-F x),by have := hx.1; positivity,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff (Real.exp_pos _).ne',← he]
  ring

theorem leaf_sign (hp : ContinuousOn p (Ioo (-a) a)) (hy : ContinuousOn y (Icc 0 a))
    (h0 : y 0 = 0) (hd : ∀ t ∈ Ioo 0 a, HasDerivAt y (q t+p t*y t) t)
    (hx : x ∈ Ioo 0 a) :
    ((∀ t ∈ Ioo 0 x, 0 < q t) → 0 < y x) ∧
    ((∀ t ∈ Ioo 0 x, q t = 0) → y x = 0) ∧
    ((∀ t ∈ Ioo 0 x, q t < 0) → y x < 0) := by
  obtain ⟨t,ht,A,hA,he⟩ := leaf hp hy h0 hd hx
  rw [he]
  exact ⟨fun h => mul_pos hA (h t ht),fun h => by rw [h t ht,mul_zero],
    fun h => mul_neg_of_pos_of_neg hA (h t ht)⟩

/-- The strip equation when p₀(x) = x^m c. The term c remains finite
at a zero of order m, even for m > 1. -/
theorem strip {x ψ : ℝ → ℝ} {t : ℝ} {m : ℕ} {c A U p d : ℝ}
    (hm : 0 < m) (hx : 0 < x t)
    (hdx : HasDerivAt x (x t * p) t)
    (hdy : HasDerivAt y ((y t-ψ (x t))*U) t)
    (hψ : HasDerivAt ψ d (x t))
    (hp : p = (x t)^m * c + (y t - ψ (x t)) * A) :
    HasDerivAt (fun s => (y s-ψ (x s))/(x s)^m)
      ((U-x t*d*A-(m:ℝ)*p) * ((y t-ψ (x t))/(x t)^m) - d*x t*c) t := by
  have hpow : HasDerivAt (fun s => (x s)^m) ((m:ℝ) * (x t)^m * p) t := by
    have he : (x t)^(m-1) * x t = (x t)^m := by rw [← pow_succ,Nat.sub_add_cancel hm]
    convert hdx.pow m using 1
    rw [← he]
    ring
  have h := (hdy.sub (hψ.comp t hdx)).div hpow (pow_ne_zero _ hx.ne')
  convert! h using 1
  simp only [Pi.sub_apply,Function.comp_apply,hp]
  field_simp
  ring

theorem strip_faces {c d X η β L : ℝ} (hη : 0 < η) (hβ : β ≠ 0)
    (hL : |L - β| ≤ |β|/2) (hf : |d*X*c| < |β| * η/2) :
    (0 < β → 0 < L*η - d*X*c ∧ L*(-η) - d*X*c < 0) ∧
    (β < 0 → L*η - d*X*c < 0 ∧ 0 < L*(-η) - d*X*c) := by
  rcases hβ.lt_or_gt with hb|hb
  · rw [abs_of_neg hb] at hL hf
    have hl := mul_le_mul_of_nonneg_right (abs_le.mp hL).2 hη.le
    exact ⟨fun h => (lt_asymm hb h).elim,fun _ => by constructor <;>
      linarith [(abs_lt.mp hf).1,(abs_lt.mp hf).2]⟩
  · rw [abs_of_pos hb] at hL hf
    have hl := mul_le_mul_of_nonneg_right (abs_le.mp hL).1 hη.le
    exact ⟨fun _ => by constructor <;> linarith [(abs_lt.mp hf).1,(abs_lt.mp hf).2],
      fun h => (lt_asymm hb h).elim⟩

end Plane.Return.Sector
