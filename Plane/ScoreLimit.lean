import Plane.ScoreEscape

/-! # Every nonconverging forward path tends to a missing height -/
noncomputable section
namespace Plane.Escape
open Real Set Filter Topology

theorem abs_of_square_limit {y : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun t => y t ^ 2) atTop (𝓝 L)) :
    Tendsto (fun t => |y t|) atTop (𝓝 (√L)) := by
  simpa only [Real.sqrt_sq_eq_abs] using h.sqrt

theorem zero_of_square_limit {y : ℝ → ℝ}
    (h : Tendsto (fun t => y t ^ 2) atTop (𝓝 0)) : Tendsto y atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs,sqrt_zero] using abs_of_square_limit h

theorem sin_abs_sq (x : ℝ) : sin |x| ^ 2 = sin x ^ 2 := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx,sin_neg,neg_sq]

private theorem label_exists {L : ℝ} (hl : 0 < L) (hs : sin L = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ L = π * n := by
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hs
  have hp : 0 < (n : ℝ) := pos_of_mul_pos_left (hn.symm ▸ hl) pi_pos.le
  have h : 0 < n := by exact_mod_cast hp
  refine ⟨n.toNat,by omega,?_⟩
  rw [← hn,mul_comm π]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg h.le).symm

namespace Path
variable {H : Formula} {U : ℕ → ℕ → Prop} {e M n : ℕ} {x y : ℝ → ℝ}
    (p : Path M H e x y) (h : BandScore U H)

include p h

theorem sin_limit {L : ℝ} (ht : Tendsto (fun t => |y t|) atTop (𝓝 L))
    (hx : Tendsto (fun t => x t^2) atTop atTop) : sin L = 0 := by
  by_contra hne
  have hp : 0 < sin L^2/2 := by positivity
  obtain ⟨a,ha⟩ := eventually_atTop.1 (((eventually_ge_atTop (0:ℝ)).and
    (hx.eventually (eventually_ge_atTop (2/(sin L^2/2))))).and
      ((((continuous_sin.tendsto _).comp ht).pow 2).eventually (Ioi_mem_nhds (half_lt_self (sq_pos_of_ne_zero hne)))))
  have hb (t : ℝ) (ht : a ≤ t) : A (H e (x t) (y t)) (x t) (y t) ≤ 0 := by
    have h₁ := (div_le_iff₀ hp).mp (ha t ht).1.2
    have h₂ : sin L^2/2 < sin |y t|^2 := (ha t ht).2
    rw [sin_abs_sq] at h₂
    nlinarith [A_le (h.nonneg e (x t) (y t)) (x t) (y t),
      mul_le_mul_of_nonneg_left h₂.le (sq_nonneg (x t)),sq_nonneg (sin (y t))]
  obtain ⟨t,ht',he⟩ := ((eventually_ge_atTop a).and
    (hx.eventually (eventually_gt_atTop (x a ^ 2)))).exists
  exact not_le_of_gt he (p.anti_x h (ha a le_rfl).1.1 hb
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht') ht')

theorem label_missing (ht : Tendsto (fun t => |y t|) atTop (𝓝 (π*n)))
    (hx : Tendsto (fun t => x t^2) atTop atTop) : ¬ U e n := by
  intro hU
  obtain ⟨η,hη,hr⟩ := accepted_barrier h M e n hU
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (Metric.tendsto_nhds.mp ht η hη))
  obtain ⟨R,hR,hR',hb⟩ := hr |x a|
  have hc := p.x_barrier (ha a le_rfl).1 hR'
    (show x a^2 ≤ R^2 by simpa using pow_le_pow_left₀ (abs_nonneg _) hR.le 2)
    (fun t ht heq => hb _ _ heq (by simpa only [Real.dist_eq] using (ha t ht).2))
  obtain ⟨t,ht',he⟩ := ((eventually_ge_atTop a).and
    (hx.eventually (eventually_gt_atTop (R^2)))).exists
  exact not_le_of_gt he (hc t ht')

theorem dichotomy :
    (Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0)) ∨
    ∃ n : ℕ, 1 ≤ n ∧ ¬ U e n ∧ Tendsto (fun t => x t^2) atTop atTop ∧
      Tendsto (fun t => |y t|) atTop (𝓝 (π*n)) ∧ ∀ t, 0 ≤ t → π*n ≤ |y t| := by
  obtain ⟨L,hL,ht,hb⟩ := anti_limit (p.anti_y h) (fun t _ => sq_nonneg _)
  rcases hL.eq_or_lt with he|hl
  · subst L
    exact Or.inl ⟨zero_of_square_limit (p.small_y h ht),zero_of_square_limit ht⟩
  have hx := p.escape_x h hl hb ht
  have hy := abs_of_square_limit ht
  obtain ⟨n,hn,heq⟩ := label_exists (sqrt_pos.mpr hl) (p.sin_limit h hy hx)
  rw [heq] at hy
  refine Or.inr ⟨n,hn,p.label_missing h hy hx,hx,hy,fun t ht => ?_⟩
  rw [← heq,← Real.sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (hb t ht)

theorem missing_escape (hn : 1 ≤ n) (hu : ¬ U e n)
    (hs : Strip n (x 0) (y 0)) : Tendsto (fun t => x t^2) atTop atTop := by
  rcases p.dichotomy h with ⟨_,hy⟩|⟨_,_,_,hx,_⟩
  · obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (hy.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 3)))).exists
    exact (not_lt_of_ge ((p.strip_invariant h hn hu hs t ht).height hn).le ht').elim
  · exact hx

end Path
end Plane.Escape
