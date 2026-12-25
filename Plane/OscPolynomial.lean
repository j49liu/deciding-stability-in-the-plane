import Plane.OscJet

/-! # Polynomial restoring forces always give global stability -/

open Set Filter Topology Polynomial

namespace Plane.Oscillator

variable {a : ℝ → ℝ}

theorem coercive_of_large_force (h : Restoring a)
    (hp : ∀ᶠ x in atTop, 1 ≤ |a x|) (hn : ∀ᶠ x in atBot, 1 ≤ |a x|) :
    Coercive a := by
  obtain ⟨P,hP⟩ := eventually_atTop.mp (hp.and (eventually_gt_atTop 0))
  obtain ⟨N,hN⟩ := eventually_atBot.mp (hn.and (eventually_lt_atBot 0))
  have hP0 := (hP P le_rfl).2
  have hN0 := (hN N le_rfl).2
  intro B
  refine ⟨max (P+|B|+1) (-N+|B|+1),fun x hx => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hx
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at h1
    have he : P < x := by linarith [abs_nonneg B]
    obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope (potential a) a he
      (potential_continuous h.continuous).continuousOn
      (fun x _ => potential_deriv h.continuous x)
    obtain ⟨ht',ht0⟩ := hP t ht.1.le
    rw [abs_of_pos (h.pos ht0),heq,le_div_iff₀ (sub_pos.mpr he)] at ht'
    linarith [h.potential_nonneg P,le_abs_self B]
  · rw [abs_of_nonpos h0] at h2
    have he : x < N := by linarith [abs_nonneg B]
    obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope (potential a) a he
      (potential_continuous h.continuous).continuousOn
      (fun x _ => potential_deriv h.continuous x)
    obtain ⟨ht',ht0⟩ := hN t ht.2.le
    have hneg := neg_of_mul_pos_right (h.strict _ ht0.ne) ht0.le
    rw [abs_of_neg hneg,heq,← neg_div,le_div_iff₀ (sub_pos.mpr he)] at ht'
    linarith [h.potential_nonneg N,le_abs_self B]

theorem polynomial_coercive (p : ℝ[X]) (h : Restoring (fun x => p.eval x)) :
    Coercive (fun x => p.eval x) := by
  have hd : 0 < p.degree := by
    by_contra! hn
    have hz := h.zero
    have hp := h.pos (show (0:ℝ)<1 by norm_num)
    rw [eq_C_of_degree_le_zero hn,eval_C] at hp hz
    linarith
  exact coercive_of_large_force h
    ((p.abs_tendsto_atTop hd).eventually (eventually_ge_atTop 1))
    ((p.abs_tendsto_atBot hd).eventually (eventually_ge_atTop 1))

theorem polynomial_gas {f : Evolution ℂ} (p : ℝ[X]) (h : Restoring (fun x => p.eval x))
    (hf : f.Solves (field (fun x => p.eval x))) : f.GAS := by
  have hp : PartialModel f (fun x => p.eval x) 1 :=
    model_of_solves (Or.inl rfl) (by simpa using hf)
  exact (hp.toModel h).gas_of_coercive h (polynomial_coercive p h)

end Plane.Oscillator
