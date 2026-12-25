import Plane.CutoffCircle
import Plane.PunctureReturn

/-!
# Contact order at the missing circles

On a band about each missing circle the radial speed is its value on
the positive real axis. We first solve that scalar equation, then use
the band to identify the scalar solution with the true radius all the
way to the section. A mean value argument gives the quadratic term.
-/

noncomputable section
namespace Plane.Cutoff
open Plane.Return.Cutoff Filter Topology Set Real

variable {H : ℝ → ℝ → ℝ} {σ r : ℝ} {n : ℕ}

def axis (σ : ℝ) (H : ℝ → ℝ → ℝ) (x : ℝ) := σ * (x * coeff H x)

theorem axis_pos_formula (σ : ℝ) (H : ℝ → ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    axis σ H x = σ * x * d (1/x^2) * sin (1/x^2)^2 := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [axis,coeff,ite_eq_right hn,Q,ite_eq_left (Complex.ofReal_im x),
    Complex.norm_real,Real.norm_of_nonneg hx.le,add_zero]
  ring

theorem axis_global (h : ContDiff ℝ 1 (coeff H)) (σ x : ℝ) :
    ∃ X, Scalar.Trajectory (axis σ H) x X := by
  let F (a : ℝ) := σ*coeff H (exp a*x:ℝ)
  have hc : ContDiff ℝ 1 F :=
    contDiff_const.mul (h.comp (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.mul contDiff_const)))
  have hb (a : ℝ) : ‖F a‖ ≤ |σ| * 2 := by
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (coeff_bounds _ _).1]
    exact mul_le_mul_of_nonneg_left (coeff_bounds _ _).2 (abs_nonneg _)
  obtain ⟨γ,hγ,hd⟩ := Radial.bounded_global F (L := ⟨|σ| * 2,by positivity⟩)
    hc.locallyLipschitz hb 0
  refine ⟨fun t => exp (γ t)*x,by simp [hγ],fun t _ => ?_⟩
  convert! ((hd t).exp.mul_const x).hasDerivWithinAt using 1
  simp only [axis,F]
  ring

def leading (σ r : ℝ) :=
  σ * r * d (1/r^2) * (cos (1/r^2) * (-(2*r)/(r^2)^2))^2

theorem sin_zero (he : radius n = r) : sin (1/r^2) = 0 := by
  rw [(radius_eq ((radius_pos n).trans_eq he) _).mp he,mul_comm]
  simpa using sin_nat_mul_pi (n+1)

theorem leading_ne (hσ : σ ≠ 0) (he : radius n = r) : leading σ r ≠ 0 := by
  have hr := (radius_pos n).trans_eq he
  have hcos : cos (1/r^2) ≠ 0 := by
    intro hn
    have := sin_sq_add_cos_sq (1/r^2)
    rw [hn,sin_zero he] at this
    norm_num at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hσ hr.ne') (d_pos _).ne')
    (pow_ne_zero _ (mul_ne_zero hcos (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity))))

theorem axis_leading (σ : ℝ) (H : ℝ → ℝ → ℝ) (he : radius n = r) :
    Tendsto (fun x => axis σ H x/(x-r)^2) (𝓝[≠] r) (𝓝 (leading σ r)) := by
  have hr := (radius_pos n).trans_eq he
  have hd : HasDerivAt (fun x : ℝ => 1/x^2) (-(2*r)/(r^2)^2) r := by
    simpa [one_div,neg_div] using! ((hasDerivAt_id' r).fun_pow 2).inv
      (by change r^2 ≠ 0; positivity)
  have hh := (hasDerivAt_iff_tendsto_slope.mp hd.sin).pow 2
  have hc : ContinuousAt (fun x : ℝ => σ*x*d (1/x^2)) r :=
    by unfold d; fun_prop (disch := positivity)
  refine (hc.continuousWithinAt.tendsto.mul hh).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with x hx
  rw [axis_pos_formula _ _ hx,slope_def_field,sin_zero he,sub_zero,div_pow]
  ring

theorem axis_flat (σ : ℝ) (H : ℝ → ℝ → ℝ) (he : radius n = r) :
    axis σ H r = 0 ∧ HasDerivAt (axis σ H) 0 r := by
  have hr := (radius_pos n).trans_eq he
  have hz : axis σ H r = 0 := by rw [axis_pos_formula σ H hr,sin_zero he]; ring
  refine ⟨hz,hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  have ht : Tendsto (fun x : ℝ => x) (𝓝[≠] r) (𝓝 r) := nhdsWithin_le_nhds
  have hh := (axis_leading σ H he).mul (ht.sub_const r)
  rw [sub_self,mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field,hz,sub_zero]
  have hn := sub_ne_zero.mpr (show x ≠ r from hx)
  field_simp


variable {X : ℝ → ℝ → ℝ} (hX : ∀ x, Scalar.Trajectory (axis σ H) x (X x))

include hX in
theorem near_time (he : radius n = r) {τ : ℝ → ℝ} (ht : ∀ x, τ x ∈ Icc 0 (2*π)) :
    Tendsto (fun x => X x (τ x)) (𝓝[≠] r) (𝓝[≠] r) := by
  obtain ⟨hz,hd⟩ := axis_flat σ H he
  have h₁ := Puncture.ratio hz hd two_pi_pos hX τ ht
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hi : Tendsto (fun x : ℝ => x) (𝓝[≠] r) (𝓝 r) := nhdsWithin_le_nhds
    have hf := (h₁.mul (hi.sub_const r)).add_const r
    rw [sub_self,mul_zero,zero_add] at hf
    refine hf.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx),sub_add_cancel]
  · filter_upwards [h₁.eventually (lt_mem_nhds zero_lt_one)] with x hx
    change X x (τ x) ≠ r
    intro hbad
    simp [hbad] at hx

include hX in
theorem axis_displacement (he : radius n = r) :
    Tendsto (fun x => (X x (2*π) - x)/(x-r)^2) (𝓝[≠] r) (𝓝 (2*π*leading σ r)) := by
  let f := axis σ H
  have hmv (x : ℝ) : ∃ t ∈ Ioo 0 (2*π), f (X x t) = (X x (2*π)-x)/(2*π) := by
    obtain ⟨t,ht,he'⟩ := exists_hasDerivAt_eq_slope (X x) (fun s => f (X x s)) two_pi_pos
      ((hX x).2.continuousOn.mono Icc_subset_Ici_self)
      (fun s hs => ((hX x).2 s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    exact ⟨t,ht,by simpa [(hX x).1] using he'⟩
  choose τ ht he' using hmv
  let y (x : ℝ) := X x (τ x)
  obtain ⟨hz,hd⟩ := axis_flat σ H he
  have h₁ := Puncture.ratio hz hd two_pi_pos hX τ (fun x => Ioo_subset_Icc_self (ht x))
  have h₂ := near_time hX he (τ := τ) (fun x => Ioo_subset_Icc_self (ht x))
  have hh := (((axis_leading σ H he).comp h₂).mul (h₁.pow 2)).const_mul (2*π)
  rw [one_pow,mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [h₂.eventually self_mem_nhdsWithin,self_mem_nhdsWithin] with x hx hx'
  have hn := sub_ne_zero.mpr (show y x ≠ r from hx)
  have hn' := sub_ne_zero.mpr (show x ≠ r from hx')
  change (2*π) * (f (y x)/(y x-r)^2 * ((y x-r)/(x-r))^2) = _
  rw [show f (y x) = (X x (2*π)-x)/(2*π) from he' x]
  field_simp


include hX in
/-- A continuous family of observations near the circle can be
checked uniformly in time by allowing the observed time to depend
arbitrarily on the initial radius. -/
theorem band (he : radius n = r) :
    ∀ᶠ x in 𝓝[≠] r, ∀ t ∈ Icc 0 (2*π),
      0 < X x t ∧ |1/(X x t)^2 - π*(n+1:ℝ)| ≤ 1/64 := by
  let good (z : ℝ) := 0 < z ∧ |1/z^2 - π*(n+1:ℝ)| ≤ 1/64
  have hr := (radius_pos n).trans_eq he
  have hv : ∀ᶠ x in 𝓝[≠] r, good x := by
    have hc : ContinuousAt (fun s : ℝ => |1/s^2 - π*(n+1:ℝ)|) r := by
      fun_prop (disch := positivity)
    have hm := hc.eventually (gt_mem_nhds (show |1/r^2 - π*(n+1:ℝ)| < 1/64 by
      rw [(radius_eq hr _).mp he]; norm_num))
    exact ((show ∀ᶠ x in 𝓝 r, 0 < x from lt_mem_nhds hr).and hm).mono
      (fun _ hx => ⟨hx.1,le_of_lt hx.2⟩) |>.filter_mono nhdsWithin_le_nhds
  have witness (x : ℝ) : ∃ s ∈ Icc 0 (2*π), good (X x s) → ∀ t ∈ Icc 0 (2*π), good (X x t) := by
    by_cases hg : ∀ t ∈ Icc 0 (2*π), good (X x t)
    · exact ⟨0,left_mem_Icc.mpr two_pi_pos.le,fun _ => hg⟩
    push Not at hg
    obtain ⟨s,hs,hs'⟩ := hg
    exact ⟨s,hs,fun h => (hs' h).elim⟩
  choose τ ht hgood using witness
  exact ((near_time hX he ht).eventually hv).mono hgood

variable {U : ℕ → ℕ → Prop} {G : ℕ → ℝ → ℝ → ℝ} {e : ℕ}

theorem equal_on_band (hs : BandScore U G) (hm : ¬ U e (n+1)) (hr : 0 < r)
    (hb : |1/r^2 - π*(n+1:ℝ)| ≤ 1/64) (t : ℝ) :
    b (G e) t r = coeff (G e) r := by
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hq : Q (G e) (spin r t) = 0 :=
    Q_vanishes hs hm (by rw [spin_norm hr.le]; exact hb)
  rw [← spin_coeff _ hr,coeff,ite_eq_right (norm_pos_iff.mp (by rw [spin_norm hr.le];exact hr)),
    hq,spin_norm hr.le,coeff,ite_eq_right hn,Complex.norm_real,Real.norm_of_nonneg hr.le,
    Q,ite_eq_left (Complex.ofReal_im r)]

/-- The two-pi displacement divided by the squared radial offset
has a nonzero limit at each missing circle, with the exact factor two-pi. -/
theorem double_displacement (hs : BandScore U G) (h : ContDiff ℝ 1 (coeff (G e)))
    (hσ : σ ≠ 0) (hm : ¬ U e (n+1)) (he : radius n = r) :
    P h σ r = r ∧ 2*π*leading σ r ≠ 0 ∧
    Tendsto (fun x => (P h σ x-x)/(x-r)^2) (𝓝[≠] r) (𝓝 (2*π*leading σ r)) := by
  have hr := (radius_pos n).trans_eq he
  have hfix := ((full_turn h σ (a := r+1)).fixed hs hσ
    (show r ∈ Ioo 0 (r+1) from ⟨hr,lt_add_one _⟩)).mpr ⟨n,hm,he⟩
  refine ⟨hfix,mul_ne_zero two_pi_pos.ne' (leading_ne hσ he),?_⟩
  choose X hX using axis_global h σ
  refine (axis_displacement hX he).congr' ?_
  filter_upwards [band hX he,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with x hx hx'
  have ha : Arc σ (b (G e)) x (X x) := by
    refine ⟨(hX x).1,(hX x).2.continuousOn.mono Icc_subset_Ici_self,fun t ht => ?_⟩
    obtain ⟨hp,hb⟩ := hx t (Ioo_subset_Icc_self ht)
    rw [equal_on_band hs hm hp hb]
    exact ⟨hp,((hX x).2 t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)⟩
  rw [(full_turn h σ (a := x+1)).ends x ⟨hx',lt_add_one _⟩ _ ha]

end Plane.Cutoff
