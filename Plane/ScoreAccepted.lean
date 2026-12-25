import Plane.ScoreLimit

/-!
# Crossing the band below an accepted label

On a crossing with X = x² positive and Y = y², the quantity
1/X + 3Y is nondecreasing. This removes logarithms and quadrature
from the crossing estimate.
-/
noncomputable section
namespace Plane.Escape
open Set Filter Topology Real

variable {n : ℕ}

theorem sin_crossing {y : ℝ} (hy : |y| ∈ Icc (π*n-2) (π*n-1)) :
    1/2 ≤ sin y ^ 2 := by
  have h : 1/2 ≤ sin (π*n - |y|)^2 := by
    have hc := cos_nonpos_of_pi_div_two_le_of_le
      (show π/2 ≤ 2*(π*n - |y|) by linarith [hy.2,pi_lt_four])
      (show 2*(π*n - |y|) ≤ π + π/2 by linarith [hy.1,pi_gt_three])
    rw [sin_sq_eq_half_sub]
    linarith
  rw [mul_comm π,sin_nat_mul_pi_sub,neg_sq,mul_pow,← pow_mul,mul_comm n,
    pow_mul] at h
  simpa [sin_abs_sq] using h

theorem crossing_neg (M : ℕ) {h x y : ℝ} (hh : 0 ≤ h) (hx : 0 < x^2)
    (hy : |y| ∈ Icc (π*n-2) (π*n-1)) :
    (2 * rate M h x y 0*x^2)/(x^2)^2 - 3*(2 * rate M h x y 1*y^2) ≤ 0 := by
  have ha : A h x y ≤ -6 := by
    nlinarith [A_le hh x y,sin_crossing hy,sq_nonneg (x*sin y)]
  have hk := factor_pos M hh x y
  have ht : 2*((1+y^2)*(-1+x^2*A h x y)) + 6*D x y*y^2*x^2 ≤ 0 := by
    have hu := mul_le_mul_of_nonneg_left ha (show 0 ≤ (1+y^2)*x^2 by positivity)
    have hv := mul_le_mul_of_nonneg_right (D_le x y) (show 0 ≤ y^2*x^2 by positivity)
    linarith [sq_nonneg y]
  simp only [rate,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [div_sub' (show (x^2)^2 ≠ 0 by positivity)]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  linarith [mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ factor M h x y*x^2 by positivity) ht]

namespace Path
variable {H : Formula} {U : ℕ → ℕ → Prop} {e M : ℕ} {x y : ℝ → ℝ}
    (p : Path M H e x y) (h : BandScore U H)

include p h

theorem escape_wide (hx : Tendsto (fun t => x t^2) atTop atTop)
    (s : ℝ) (hs : 0 ≤ s) : 1/4 < x s^2 := by
  by_contra! hsmall
  have ha : |x s| ≤ 1/2 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop s).and
    (hx.eventually (eventually_gt_atTop ((1/2)^2)))).exists
  exact not_le_of_gt ht' (p.small_strip h hs (by norm_num) le_rfl ha t ht)

theorem crossing {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hx : Tendsto (fun t => x t^2) atTop atTop)
    (hy : ∀ u ∈ Icc s t, |y u| ∈ Icc (π*n-2) (π*n-1)) :
    -(x t^2)⁻¹ - 3*y t^2 ≤ -(x s^2)⁻¹ - 3*y s^2 := by
  let f (u : ℝ) := -(x u^2)⁻¹ - 3*y u^2
  let g (u : ℝ) := (2*rs M H e x y u 0*x u^2)/(x u^2)^2 - 3*(2*rs M H e x y u 1*y u^2)
  have hx' (u : ℝ) (hu : u ∈ Icc s t) : 0 < x u ^ 2 := by
    linarith [p.escape_wide h hx u (hs.trans hu.1)]
  have hd (u : ℝ) (hu : u ∈ Icc s t) : HasDerivWithinAt f (g u) (Ici 0) u := by
    have h₀ := hs.trans hu.1
    convert! ((p.dx u h₀).inv (hx' u hu).ne').neg.sub ((p.dy u h₀).const_mul 3) using 1
    unfold g
    ring
  have ha : AntitoneOn f (Icc s t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun u hu => (hd u hu).continuousWithinAt.mono (fun _ hv => hs.trans hv.1))
      (fun u hu => (hd u (interior_subset hu)).mono
        (fun _ hv => hs.trans (interior_subset hv).1)) ?_
    intro u hu
    exact crossing_neg M (h.nonneg _ _ _) (hx' u (interior_subset hu)) (hy u (interior_subset hu))
  exact ha (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst


theorem anti_abs : AntitoneOn (fun t => |y t|) (Ici 0) :=
  fun _ hu _ hv hle => sq_le_sq.mp (p.anti_y h hu hv hle)

theorem crossing_impossible (hn : 1 ≤ n)
    (hx : Tendsto (fun t => x t^2) atTop atTop) (h₀ : π*n-1 ≤ |y 0|)
    {T : ℝ} (hT : 0 ≤ T) (h₁ : |y T| ≤ π*n-2) : False := by
  have hc : ContinuousOn (fun u => |y u|) (Icc 0 T) := p.cy.abs.mono Icc_subset_Ici_self
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' hT hc
    (show π*n-1 ∈ Icc |y T| |y 0| from ⟨by linarith,h₀⟩)
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' hs.2 (hc.mono (Icc_subset_Icc_left hs.1))
    (show π*n-2 ∈ Icc |y T| |y s| from ⟨h₁,by linarith⟩)
  have hband (u : ℝ) (hu : u ∈ Icc s t) : |y u| ∈ Icc (π*n-2) (π*n-1) := by
    rw [← ht', ← hs']
    exact ⟨p.anti_abs h (hs.1.trans hu.1) (hs.1.trans ht.1) hu.2,
      p.anti_abs h hs.1 (hs.1.trans hu.1) hu.1⟩
  have hb := p.crossing h hs.1 ht.1 hx hband
  dsimp only at hs' ht'
  rw [← sq_abs (y t),← sq_abs (y s),ht',hs'] at hb
  have hp : π ≤ π*n := le_mul_of_one_le_right pi_pos.le (by exact_mod_cast hn)
  have hsmall : (x t^2)⁻¹ < 4 := by
    simpa using one_div_lt_one_div_of_lt (by norm_num)
      (p.escape_wide h hx t (hs.1.trans ht.1))
  linarith [pi_gt_three,show 0 ≤ (x s^2)⁻¹ by positivity]

theorem accepted_band (hn : 1 ≤ n) (hu : U e n) (h₀ : |abs (y 0) - π*n| ≤ 1/64) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  rcases p.dichotomy h with hc|⟨m,_,hm,hx,hy,hle⟩
  · exact hc
  rw [abs_le] at h₀
  have hlt : m < n := by
    by_contra! hge
    have hneq : m ≠ n := fun heq => hm (heq.symm ▸ hu)
    have hnm : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
    linarith [hle 0 le_rfl,mul_le_mul_of_nonneg_left hnm pi_pos.le,pi_gt_three]
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
  have hgap : π*m < π*n-2 := by
    linarith [mul_le_mul_of_nonneg_left hmn pi_pos.le,pi_gt_three]
  obtain ⟨T,hT,hT'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hy.eventually (Iio_mem_nhds hgap))).exists
  exact (p.crossing_impossible h hn hx (by linarith) hT (le_of_lt hT')).elim

theorem accepted_converge (hn : 1 ≤ n) (hu : U e n) (hs : Strip n (x 0) (y 0)) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) :=
  p.accepted_band h hn hu (hs.in_band hn)

end Path
end Plane.Escape
