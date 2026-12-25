import Plane.OscPotential
import Plane.CrossData

/-! # Uniform degree from the crossing estimates -/

open Set Filter Topology

namespace Plane.Oscillator

variable {K : ℝ → ℝ} {d k : ℕ}

theorem score_deriv (h : Differentiable ℝ K) (x : ℝ) :
    deriv (score K) x = K (x^2) - 1 + 2*x^2*deriv K (x^2) := by
  have dx := hasDerivAt_id' x
  have hd := dx.mul ((((h _).hasDerivAt.comp x (dx.fun_pow 2))).sub_const 1)
  have hh : HasDerivAt (score K) (K (x^2) - 1 + 2*x^2*deriv K (x^2)) x := by
    convert hd using 1
    · rfl
    · norm_num
      ring
  exact hh.deriv

private theorem scaled_bound {C R t : ℝ} (hC : 0 < C) (hR : 1 ≤ R)
    (ht : t ∈ Icc R (R+1))
    (hb : ∀ x : ℝ, 1 ≤ |x| → |K x| ≤ C * (1+|x|)^d) :
    |K (t^2)| ≤ (C*5^d) * R^(2*d) := by
  have h1 := hR.trans ht.1
  have h2 : t^2 ≤ 4*R^2 := by
    nlinarith [ht.2, mul_self_le_mul_self (show 0 ≤ t by linarith)
      (show t ≤ 2*R by linarith [ht.2])]
  have he := hb (t^2) (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)
  rw [abs_of_nonneg (sq_nonneg t)] at he
  refine he.trans ?_
  rw [pow_mul,mul_assoc,← mul_pow]
  gcongr
  nlinarith

theorem score_growth (h : Differentiable ℝ K)
    {C B : ℝ} (hC : 0 < C) (hB : 0 < B)
    (hv : ∀ x : ℝ, 1 ≤ |x| → |K x| ≤ C * (1+|x|)^d)
    (hd : ∀ x : ℝ, 1 ≤ |x| → |deriv K x| ≤ B * (1+|x|)^k) :
    Growth (score K) (C*5^d + 1 + 8*(B*5^k)) (max (2*d) (2+2*k)) := by
  refine ⟨by unfold score; fun_prop, by
    have h1 : 0 ≤ C*5^d := by positivity
    have h2 : 0 ≤ 8*(B*5^k) := by positivity
    linarith,?_⟩
  intro R hR t ht
  have h1 := hR.trans ht.1
  have h2 : t^2 ≤ 4*R^2 := by
    nlinarith [ht.2, mul_self_le_mul_self (show 0 ≤ t by linarith)
      (show t ≤ 2*R by linarith [ht.2])]
  let m := max (2*d) (2+2*k)
  have hx : |K (t^2)-1| ≤ (C*5^d + 1) * R^m := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, add_mul,one_mul]
    exact add_le_add ((scaled_bound hC hR ht hv).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR (le_max_left _ _)) (by positivity))) (one_le_pow₀ hR)
  have hy : |2*t^2*deriv K (t^2)| ≤ 8*(B*5^k)*R^m := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*t^2)]
    calc
      _ ≤ (8*R^2) * ((B*5^k) * R^(2*k)) :=
        mul_le_mul (by linarith) (scaled_bound hB hR ht hd) (abs_nonneg _) (by positivity)
      _ = 8*(B*5^k)*R^(2+2*k) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_right _ _))
        (by positivity)
  rw [score_deriv h,add_mul]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem data_growth {U : ℕ → ℕ → Prop} {H : ℕ → ℝ → ℝ} (h : Cross.Data U H) :
    ∃ d : ℕ, ∀ e, ∃ C : ℝ, Growth (score (H e)) C d := by
  obtain ⟨d,hv⟩ := h.growth 0
  obtain ⟨k,hd⟩ := h.growth 1
  refine ⟨max (2*d) (2+2*k),fun e => ?_⟩
  obtain ⟨C,hC,hv⟩ := hv e
  obtain ⟨B,hB,hd⟩ := hd e
  rw [iteratedDeriv_zero] at hv
  rw [iteratedDeriv_one] at hd
  exact ⟨_,score_growth ((h.smooth e).differentiable (by simp)) hC hB hv hd⟩

end Plane.Oscillator
