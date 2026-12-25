import Plane.PoleGevrey
import Plane.PunctureField

/-! # Gevrey regularity for the inverse-square interpolation examples -/
noncomputable section
namespace Plane.Puncture
open Pole Radial Interpolation
open scoped ContDiff
variable {Q : ℕ → ℕ → Prop} (w : Schedule Q) (e : ℕ)

theorem planar_gevrey :
    OnCompact (field (flat w e)) ∧ OnCompact (field (-flat w e)) := by
  let f := straight (flat w e)
  let g (p : Space) := extension w e (reciprocal p) * R p
  have h (z : ℂ) (hz : z ≠ 0) : f z = g (embed z) := by
    have hr : R (embed z) = z := Complex.re_add_im z
    simp only [g,f,straight,hr,flat_pos w e (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)),
      extends_real,reciprocal,sq_real,Complex.ofReal_inv]
  have hs : ContDiff ℝ ∞ f :=
    (Complex.ofRealCLM.contDiff.comp ((extension_smooth w e).1.comp
      (contDiff_norm_sq ℝ))).mul contDiff_id
  have ha (z : ℂ) : AnalyticAt ℂ (extension w e) z :=
    ((extends_entire w e).differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ _)
  obtain ⟨u,hu,hb⟩ := Interpolation.damping w e
  have hd (v : ℝ) (hv : u ≤ v) (z : ℂ) (hz : ‖z - ((v-1:ℝ):ℂ)‖ ≤ 1/4) :
      ‖extension w e z‖ ≤ Real.exp 1 * Gevrey.damping (1/4) v :=
    (hb v hv z hz).trans (le_mul_of_one_le_left (Real.exp_pos _).le
      (Real.one_le_exp_iff.mpr zero_le_one))
  have h0 : f 0 = 0 := by simp [f,straight]
  have ht := (damped (f := f) r_good h ha hu hd h0 (fun _ _ => hs.contDiffAt)).2.2
  have hh := ht.onCompact (g := g) h fun _ hz =>
    ((ha _).comp (analytic_reciprocal hz)).mul (analytic_R _)
  let J (z : ℂ) := Complex.I*z
  have hj : ContDiff ℝ ∞ J := contDiff_const.mul contDiff_id
  have h1 : field (flat w e) = f + J := by funext z; simp [field,f,straight,J,add_mul]
  have h2 : field (-flat w e) = -f + J := by funext z; simp [field,f,straight,J,add_mul]
  rw [h1,h2]
  exact ⟨hh.add rotation_compact hs hj,hh.neg.add rotation_compact hs.neg hj⟩

end Plane.Puncture
