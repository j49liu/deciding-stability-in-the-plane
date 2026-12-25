import Plane.ScoreDecay

/-!
# Escape when the limiting height is positive

For squared coordinates X and Y we use the monotone quantity
B Y - 1 / (1 + X)^2. It avoids any appeal to recurrence of a
compact rectangle. A positive limit for the reciprocal term would
force boundedness, and hence convergence of Y to zero.
-/
noncomputable section
namespace Plane.Escape
open Real Set Filter Topology

private theorem guard (M : ℕ) {h x y B : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ B)
    (hc : 4*(1+y^2) ≤ B*y^2) :
    B*(2*rate M h x y 1*y^2) +
      2*(2*rate M h x y 0*x^2)/(1+x^2)^3 ≤ 0 := by
  let k := factor M h x y
  have hk : 0 < k := factor_pos M hh _ _
  have hq : 0 < 1 + x^2 := by positivity
  have hy : rate M h x y 1 ≤ -(k/(1+x^2)) := by
    change k * (-D x y) ≤ _
    rw [D,mul_neg,neg_le_neg_iff,mul_add,mul_one_div]
    exact le_add_of_nonneg_left (by positivity)
  have hx : rate M h x y 0 ≤ k * ((1+y^2)*(2*x^2)) := by
    change k * ((1+y^2)*(-1+x^2*A h x y)) ≤ _
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left (A_upper hh x y) (sq_nonneg x)])
      (by positivity)) hk.le
  have h₁ := mul_le_mul_of_nonneg_right hy (show 0 ≤ 2*B*y^2 by positivity)
  have h₂ : 2*(2*rate M h x y 0*x^2)/(1+x^2)^3 ≤ 8*k*(1+y^2)/(1+x^2) := by
    field_simp
    have h₃ := mul_le_mul_of_nonneg_left (show x^2*x^2 ≤ (1+x^2)^2 by nlinarith)
      (show 0 ≤ k*(1+y^2) by positivity)
    linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  rw [show 8*k*(1+y^2)/(1+x^2) = 8*(k/(1+x^2))*(1+y^2) by ring] at h₂
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ k/(1+x^2) by positivity)]

namespace Path
variable {H : Formula} {U : ℕ → ℕ → Prop} {e M : ℕ} {x y : ℝ → ℝ}
    (p : Path M H e x y) (h : BandScore U H)

include p h

theorem reciprocal_limit {L : ℝ} (hl : 0 < L) (hb : ∀ t, 0 ≤ t → L ≤ y t^2)
    (ht : Tendsto (fun t => y t^2) atTop (𝓝 L)) :
    Tendsto (fun t => (1 / (1+x t^2)^2 : ℝ)) atTop (𝓝 0) := by
  let B := 4*(1+y 0^2)/L
  have hp : 0 < B := by unfold B; positivity
  have hc (t : ℝ) (h₀ : 0 ≤ t) : 4*(1+y t^2) ≤ B*y t^2 := by
    have h₁ := p.anti_y h (mem_Ici.mpr le_rfl) (mem_Ici.mpr h₀) h₀
    have he : B*L = 4*(1+y 0^2) := div_mul_cancel₀ _ hl.ne'
    linarith [mul_le_mul_of_nonneg_left (hb t h₀) hp.le]
  let W (t : ℝ) := B*y t^2 - 1/(1+x t^2)^2
  have hd (t : ℝ) (h₀ : 0 ≤ t) : HasDerivWithinAt W
      (B*(2*rs M H e x y t 1*y t^2) + 2*(2*rs M H e x y t 0*x t^2)/(1+x t^2)^3)
      (Ici 0) t := by
    have hf := (((p.dx t h₀).const_add 1).pow 2).inv (show (1+x t^2)^2 ≠ 0 by positivity)
    simp only [W,one_div]
    convert! ((p.dy t h₀).const_mul B).sub hf using 1
    norm_num
    field_simp
    ring
  have ha := anti_ray hd (fun t h₀ => guard M (h.nonneg _ _ _) hp.le (hc t h₀))
  have hb' (t : ℝ) (_ : 0 ≤ t) : -1 ≤ W t := by
    have hs : 1/(1+x t^2)^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    unfold W
    linarith [show 0 ≤ B*y t^2 by positivity]
  obtain ⟨l,_,hw,_⟩ := anti_limit ha hb'
  have ht' : Tendsto (fun t => (1/(1+x t^2)^2 : ℝ)) atTop (𝓝 (B*L-l)) := by
    simpa [W] using (ht.const_mul B).sub hw
  have h₀ : 0 ≤ B*L-l := ge_of_tendsto ht' (Eventually.of_forall fun t => by positivity)
  rcases h₀.eq_or_lt with h₀ | h₀
  · rwa [h₀]
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (ht'.eventually (Ioi_mem_nhds (half_lt_self h₀))))
  have hpos := half_pos h₀
  have hu (t : ℝ) (hat : a ≤ t) : x t^2 ≤ 1/((B*L-l)/2) := by
    have he := (lt_div_iff₀ (by positivity : 0 < (1+x t^2)^2)).mp (ha t hat).2
    exact le_trans (show x t ^ 2 ≤ (1+x t^2)^2 by nlinarith)
      ((le_div_iff₀ hpos).mpr (by linarith))
  exact (hl.ne (tendsto_nhds_unique (p.bounded_y h (ha a le_rfl).1 hu) ht)).elim

theorem escape_x {L : ℝ} (hl : 0 < L) (hb : ∀ t, 0 ≤ t → L ≤ y t^2)
    (ht : Tendsto (fun t => y t^2) atTop (𝓝 L)) :
    Tendsto (fun t => x t^2) atTop atTop := by
  have ht' := p.reciprocal_limit h hl hb ht
  refine tendsto_atTop.2 fun R => ?_
  filter_upwards [ht'.eventually (Iio_mem_nhds
    (show 0 < 1/(1+|R|)^2 by positivity))] with t hR
  by_contra! hlt
  have hi := pow_le_pow_left₀ (show 0 ≤ 1+x t^2 by positivity)
    (add_le_add_right (hlt.le.trans (le_abs_self R)) 1) 2
  exact not_le_of_gt hR (one_div_le_one_div_of_le (by positivity) hi)

end Path
end Plane.Escape
