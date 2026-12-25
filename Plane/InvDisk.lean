import Plane.Inversion
import Plane.FlowLipschitz

/-! # Analyticity off the pole and invariance of the closed unit disk -/
noncomputable section
namespace Plane.Escape
open Plane.Evolution Index Filter Topology Set
variable {H : Formula} {M : ℕ}

theorem norm_analytic (z : ℂ) : AnalyticAt ℝ (fun y : ℂ => ‖y‖^2) z := by
  let A : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  have h : AnalyticAt ℝ (fun y : ℂ => inner ℝ y y) z :=
    (A.analyticAt_bilinear _).comp₂ analyticAt_id analyticAt_id
  simpa only [real_inner_self_eq_norm_sq] using h

theorem pole_analytic (h : EscapeFamily H M) (e : ℕ)
    {c : ℂ → ℝ} (hc : ∀ z, AnalyticAt ℝ c z) (w : ℂ) (hw : w ≠ 0) :
    AnalyticAt ℝ (invField (scaled coords c M H e)) w := by
  have hv : AnalyticAt ℝ invPoint w := by
    rw [show (invPoint : ℂ → ℂ) = fun z => (‖z‖^2)⁻¹ • z from funext invPoint_def]
    exact ((norm_analytic w).inv (by positivity)).smul analyticAt_id
  have hF (p : Pt) : AnalyticAt ℝ (field M H e) p :=
    AnalyticAt.pi (f := fun i x => field M H e x i)
      (fun i => (h.formula i).analytic e _ (mem_univ _))
  have hs : AnalyticAt ℝ (fun y => scaled coords c M H e (invPoint y)) w :=
    ((hc _).comp hv).smul ((coords.symm.analyticAt _).comp
      ((hF _).comp ((coords.analyticAt _).comp hv)))
  let A : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  have hmul : AnalyticAt ℝ
      (fun y => 2 * inner ℝ y (scaled coords c M H e (invPoint y))) w :=
    analyticAt_const.mul ((A.analyticAt_bilinear _).comp₂ analyticAt_id hs)
  exact (hmul.smul analyticAt_id).sub ((norm_analytic w).smul hs)

theorem scaled_inward (h : EscapeFamily H M) (e : ℕ)
    {c : ℂ → ℝ} (hp : ∀ z, 0 < c z) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    inner ℝ z (scaled coords c M H e z) ≤ 0 := by
  have hy : |coords z 1| ≤ 1 := (Complex.abs_im_le_norm z).trans hz
  have h0 := h.score.nonneg e (coords z 0) (coords z 1)
  have h₁ := rate_x_neg_of_A M h0 (A_neg_of_low_height h0 hy (coords z 0)).le
  have h₂ := rate_y_neg M h0 (coords z 0) (coords z 1)
  rw [scaled,real_inner_smul_right]
  apply mul_nonpos_of_nonneg_of_nonpos (hp _).le
  rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  change field M H e (coords z) 0 * coords z 0 - field M H e (coords z) 1 * -coords z 1 ≤ 0
  simp only [field,mul_neg,sub_neg_eq_add,mul_assoc,← sq]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg h₁.le (sq_nonneg _))
    (mul_nonpos_of_nonpos_of_nonneg h₂.le (sq_nonneg _))

theorem invariant (h : EscapeFamily H M) (e : ℕ)
    {c : ℂ → ℝ} (hp : ∀ z, 0 < c z) {g : Evolution ℂ}
    (hg : g.Solves (invField (scaled coords c M H e))) (ha : ∀ x, g.Attracted x) :
    (∀ x, ‖x‖ ≤ 1 → ∀ t, 0 ≤ t → ‖g.run x t‖ ≤ 1) ∧
    (∀ x, ∀ᶠ t in atTop, ‖g.run x t‖ < 1) := by
  refine ⟨fun x hx t ht => hg.invariant_ball ?_ hx ht ((ha x).1 _ ht),fun x => ?_⟩
  · intro w hw
    rw [invField_radial]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply scaled_inward h e hp
    rw [invPoint_norm]
    exact inv_le_one_of_one_le₀ hw
  · simpa only [dist_zero_right] using Metric.tendsto_nhds.mp (ha x).2 1 zero_lt_one

end Plane.Escape
