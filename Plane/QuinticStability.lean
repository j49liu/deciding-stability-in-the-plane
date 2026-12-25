import Plane.QuinticOrbit

/-!
# Instability at the zero parameter

Starting on the positive imaginary axis, the orbit must leave the disk
of radius 1/8. Otherwise the strict inward inequality on the boundary
x/y = y keeps the trajectory in the wedge forever, and the imaginary
coordinate has a positive lower bound on its rate of increase.
-/

noncomputable section
namespace Plane.Quintic
open Evolution Set

private theorem wedge {w : ℂ} (hp : 0 < w.im) (hv : w.im ≤ 1/8)
    (hs : 0 ≤ slope w) (hl : slope w ≤ w.im) :
    w.im^3/2 ≤ gain 0 w * w.im ∧ shear w < gain 0 w * w.im := by
  have hx : w.re^2 ≤ w.im^4 := by
    have he : w.re = slope w * w.im := (div_mul_cancel₀ _ hp.ne').symm
    rw [he,mul_pow,show w.im^4 = w.im^2 * w.im^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hl _) (sq_nonneg _)
  have h₂ : w.im^2 ≤ 1/64 := by nlinarith
  have h₄ : w.im^4 ≤ w.im^2/64 := by
    linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg w.im)]
  have hr : ‖w‖^2 ≤ 2*w.im^2 := by rw [norm_sq]; linarith [sq_nonneg w.im]
  have h₁ : w.im^2/2 ≤ gain 0 w := by
    unfold gain
    linarith [pow_le_pow_left₀ (sq_nonneg ‖w‖) hr 2,sq_nonneg w.im]
  have hd : w.im^3/2 ≤ gain 0 w*w.im := by
    linarith [mul_le_mul_of_nonneg_right h₁ hp.le]
  refine ⟨hd,lt_of_lt_of_le ?_ hd⟩
  unfold shear
  linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ w.im^3 by positivity),
    show 0 < w.im^3 by positivity]

theorem leaves (z : ℂ) (hx : z.re = 0) (hz : 0 < z.im) :
    ∃ t, 0 ≤ t ∧ 1/8 ≤ ‖path 0 z t‖ := by
  by_contra! small
  let y (t : ℝ) := (path 0 z t).im
  let s (t : ℝ) := slope (path 0 z t)
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < y t := by
    obtain ⟨c,hc,he⟩ := vertical 0 z t ht
    exact pos_of_mul_pos_right (he.symm ▸ hz) hc.le
  have hu (t : ℝ) (ht : 0 ≤ t) : y t ≤ 1/8 :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (small t ht).le
  have hs (t : ℝ) (ht : 0 ≤ t) : 0 ≤ s t := by
    simpa [s,slope,hx] using mono_slope 0 hz.ne' (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  let d (t : ℝ) := gain 0 (path 0 z t) * y t
  let q (t : ℝ) := shear (path 0 z t) - d t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun u => s u - y u) (q t) t :=
    (hd_slope 0 hz.ne' t ht).sub (hd_y 0 z t ht)
  have hle (t : ℝ) (ht : 0 ≤ t) : s t ≤ y t := by
    apply sub_nonpos.mp
    refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t)
      (f := fun u => s u-y u) (f' := q) (B := fun _ => 0) (B' := fun _ => 0)
      (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
      (fun u hu => (hd u hu.1).hasDerivWithinAt)
      (by simpa [s,y,slope,hx] using hz.le) (fun u => hasDerivAt_const u _)
      (fun u hu he => ?_) (right_mem_Icc.mpr ht)
    exact sub_neg.mpr (wedge (hp u hu.1) (show y u ≤ 1/8 from
      (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (small u hu.1).le))
      (hs u hu.1) (sub_eq_zero.mp he).le).2
  have hv (t : ℝ) (ht : 0 ≤ t) : y t^3/2 ≤ d t :=
    (wedge (hp t ht) (hu t ht) (hs t ht) (hle t ht)).1
  have hm : MonotoneOn y (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hd_y 0 z t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd_y 0 z t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ?_)
    have h := hp t (interior_subset ht)
    exact le_trans (by positivity) (hv _ (interior_subset ht))
  have hl (t : ℝ) (ht : 0 ≤ t) : z.im^3/2 ≤ d t := by
    have hb : z.im ≤ y t := by
      simpa only [y,start] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz.le hb 3) (by norm_num)).trans (hv t ht)
  obtain ⟨t,ht,hh⟩ := unbounded_of_positive (hd_y 0 z) (by positivity : 0 < z.im^3/2) hl (1/8)
  exact (hu t ht).not_gt hh

theorem unstable : ¬ (flow 0).LS := by
  intro h
  obtain ⟨δ,hδ,hb⟩ := h (1/8) (by norm_num)
  let z : ℂ := ⟨0,δ/2⟩
  have hz : ‖z‖ < δ := by
    have he : ‖z‖^2 = 0^2+(δ/2)^2 := norm_sq _
    nlinarith
  obtain ⟨t,ht,hx⟩ := leaves z rfl (show 0 < δ/2 by positivity)
  exact hx.not_gt (hb z hz t ht).2

theorem ls_iff (a : ℝ) : ODE.LS (field a) ↔ a ≠ 0 := by
  rw [← (realizes a).ls]
  exact ⟨fun h he => unstable (he ▸ h),stable⟩

theorem gas_iff (a : ℝ) : ODE.GAS (field a) ↔ a ≠ 0 :=
  ⟨fun h => (ls_iff a).mp h.1,fun ha => ⟨(ls_iff a).mpr ha,basin a⟩⟩

theorem las_iff (a : ℝ) : ODE.LAS (field a) ↔ a ≠ 0 :=
  ⟨fun h => (ls_iff a).mp h.1,fun ha =>
    ⟨(ls_iff a).mpr ha,1,one_pos,fun z _ => basin a z⟩⟩

end Plane.Quintic
