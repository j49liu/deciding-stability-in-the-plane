import Plane.ApproxStencil
import Plane.ApproxMixed

/-!
# Mixed forward differences and the mean value theorem

The mean value theorem acts on the whole translated difference, so
each scalar difference equals a partial derivative at one nearby point.
-/
noncomputable section
namespace Plane.Approx
open Euler.Net Scalar.Numeric Filter Metric
open scoped ContDiff

private theorem translate_deriv {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f)
    (L : Stencil) (x : Pt) (b : Bool) (t : ℝ) :
    HasDerivAt (fun s => applyAt L f (x + s • axis b))
      (applyAt L (mixed [b] f) (x + t • axis b)) t := by
  induction L with
  | nil => simpa [applyAt] using hasDerivAt_const t (0:ℝ)
  | cons p L ih =>
    have hd : HasDerivAt (fun s : ℝ => pt p.2 + (x + s • axis b)) (axis b) t := by
      simpa using (((hasDerivAt_id' t).smul_const (axis b)).const_add x).const_add (pt p.2)
    have hh := ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hd
    simpa only [applyAt, List.map_cons, List.sum_cons, Function.comp_def, mixed]
      using! (hh.const_mul (val p.1)).add ih

private theorem one_step {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (L : Stencil)
    (x : Pt) (b : Bool) {N : ℕ} (hN : 0 < N) :
    ∃ t ∈ Set.Ioo (0:ℝ) (1/N), applyAt (advance N L b) f x =
      applyAt L (mixed [b] f) (x + t • axis b) := by
  have hd := translate_deriv hf L x b
  have hp : 0 < (1:ℝ)/N := by positivity
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope
    (fun s => applyAt L f (x + s • axis b))
    (fun s => applyAt L (mixed [b] f) (x + s • axis b)) hp
    (continuous_iff_continuousAt.mpr (fun s => (hd s).continuousAt)).continuousOn
    (fun s _ => hd s)
  refine ⟨t, ht, ?_⟩
  rw [he, applyAt_advance, zero_smul, add_zero, sub_zero]
  simp only [one_div, div_inv_eq_mul, mul_comm]

private theorem mixed_snoc (f : Pt → ℝ) (w : List Bool) (b : Bool) :
    mixed (w ++ [b]) f = mixed w (mixed [b] f) := by
  induction w with
  | nil => rfl
  | cons c w ih => simp only [List.cons_append, mixed, ih]

theorem stencil_mvt {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (i : ℕ)
    (w : List Bool) {N : ℕ} (hN : 0 < N) (x : Pt) :
    ∃ y : Pt, ‖y - (pt i + x)‖ ≤ (w.length:ℝ) / N ∧
      applyAt (stencil N i w) f x = mixed w f y := by
  induction w using List.reverseRecOn generalizing x f with
  | nil => exact ⟨pt i + x, by simp, by simp [stencil, applyAt, mixed]⟩
  | append_singleton w b ih =>
    obtain ⟨t, ht, he⟩ := one_step hf (stencil N i w) x b hN
    obtain ⟨y, hy, hz⟩ := ih (mixed_smooth hf [b]) (x + t • axis b)
    refine ⟨y, ?_, ?_⟩
    · have ht' := dist_triangle y (pt i + (x + t • axis b)) (pt i + x)
      simp only [dist_eq_norm_sub] at ht'
      refine ht'.trans ?_
      rw [← add_assoc (pt i) x, add_sub_cancel_left, norm_smul, norm_axis, mul_one,
        Real.norm_of_nonneg ht.1.le, List.length_append, List.length_singleton,
        Nat.cast_add, Nat.cast_one, add_div]
      rw [← add_assoc (pt i) x] at hy
      exact add_le_add hy ht.2.le
    · rw [mixed_snoc, ← hz, ← he]
      simp [stencil, List.foldl_append]


def denominator (n B D : ℕ) := n + 1 + B * n * D

/-- The step is small enough to stay inside the larger ball and to make
the variation of the requested mixed derivative at most 1/D. -/
theorem stencil_bound {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (i : ℕ) (w : List Bool)
    {B R D : ℕ} (hb : ∀ x : Pt, ‖x‖ ≤ ((R+1:ℕ):ℝ) →
      ‖iteratedFDeriv ℝ (1+w.length) f x‖ ≤ B)
    (hi : ‖pt i‖ ≤ (R:ℝ)) (hD : 0 < D) :
    |applyAt (stencil (denominator w.length B D) i w) f 0 - mixed w f (pt i)| ≤ (1:ℝ)/D := by
  let N := denominator w.length B D
  have hN : 0 < N := by unfold N denominator; omega
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨y, hy, he⟩ := stencil_mvt hf i w hN 0
  rw [add_zero] at hy
  have hu : (w.length:ℝ) / N ≤ 1 := by
    rw [div_le_iff₀ hp, one_mul]
    exact_mod_cast (show w.length ≤ N by unfold N denominator; omega)
  have hs : pt i ∈ closedBall (0:Pt) ((R+1:ℕ):ℝ) := by
    rw [mem_closedBall, dist_zero_right, Nat.cast_succ]
    exact hi.trans (le_add_of_nonneg_right zero_le_one)
  have ht : y ∈ closedBall (0:Pt) ((R+1:ℕ):ℝ) := by
    rw [mem_closedBall, dist_zero_right, Nat.cast_succ]
    have hz := (norm_add_le (pt i) (y - pt i)).trans (add_le_add hi (hy.trans hu))
    rwa [add_sub_cancel] at hz
  have hd (x : Pt) (hx : x ∈ closedBall (0:Pt) ((R+1:ℕ):ℝ)) :
      ‖fderiv ℝ (mixed w f) x‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one]
    exact (mixed_le hf w 1 x).trans (hb x (by simpa [mem_closedBall] using hx))
  rw [he, ← Real.norm_eq_abs]
  refine le_trans ((convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((mixed_smooth hf w).differentiable (by simp)) z) hd hs ht)
    ((mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg B)).trans ?_)
  rw [← mul_div_assoc, div_le_div_iff₀ hp (by positivity), one_mul]
  exact_mod_cast (show B * w.length * D ≤ N by unfold N denominator; omega)

end Plane.Approx
