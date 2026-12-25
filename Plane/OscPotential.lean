import Plane.OscForce

/-!
# Divergence of the potential at unbounded crossings

The width of an interval of small score can decay polynomially.
Taking a sufficiently high odd power makes the contribution from
one such interval arbitrarily large.
-/

open Set Filter Metric Topology
open Plane.Evolution

namespace Plane.Oscillator

variable {q K : ℝ → ℝ} {C R : ℝ} {d N : ℕ}

/-- A polynomial upper bound on the derivative on unit intervals. -/
structure Growth (q : ℝ → ℝ) (C : ℝ) (d : ℕ) : Prop where
  diff : Differentiable ℝ q
  constant : 1 ≤ C
  bound : ∀ R : ℝ, 1 ≤ R → ∀ t ∈ Icc R (R+1), |deriv q t| ≤ C * R^d

theorem Growth.width (h : Growth q C d) (hR : 1 ≤ R) (hz : q R = 0)
    {t : ℝ} (ht : t ∈ Icc R (R+(C*R^d)⁻¹)) : |q t| ≤ 1 := by
  have hlarge : 1 ≤ C * R^d := one_le_mul_of_one_le_of_one_le h.constant (one_le_pow₀ hR)
  have hpos := zero_lt_one.trans_le hlarge
  have hdiff := (convex_Icc R (R+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := q) (f' := deriv q) (C := C*R^d)
    (fun x _ => (h.diff x).hasDerivAt.hasDerivWithinAt)
    (fun x hx => by simpa [Real.norm_eq_abs] using h.bound R hR x hx)
    (left_mem_Icc.mpr (by linarith : R ≤ R+1))
    (show t ∈ Icc R (R+1) from ⟨ht.1,ht.2.trans (add_le_add_right
      (inv_le_one_of_one_le₀ hlarge) R)⟩)
  rw [hz,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.1)] at hdiff
  have hw : t-R ≤ (C*R^d)⁻¹ := by linarith [ht.2]
  exact hdiff.trans ((mul_le_mul_of_nonneg_left hw hpos.le).trans
    (mul_inv_cancel₀ hpos.ne').le)

theorem Growth.interval_lower (h : Growth q C d) (hR : 1 ≤ R) (hz : q R = 0)
    (hN : d ≤ 2*N) :
    R * Real.exp (-1) / C ≤ potential (force q N) (R + (C*R^d)⁻¹) := by
  have hp := zero_lt_one.trans_le hR
  have hC := zero_lt_one.trans_le h.constant
  have ha := force_restoring h.diff.continuous N
  have hlt : R < R + (C*R^d)⁻¹ := lt_add_of_pos_right _ (by positivity)
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope (potential (force q N)) (force q N)
    hlt (potential_continuous ha.continuous).continuousOn
    (fun x _ => potential_deriv ha.continuous x)
  have hd : Real.exp (-1) ≤ damping (q t) := by
    apply Real.exp_le_exp.mpr
    have hs := pow_le_pow_left₀ (abs_nonneg _) (h.width hR hz (Ioo_subset_Icc_self ht)) 2
    rw [sq_abs,one_pow] at hs
    linarith
  have ht0 := hp.trans ht.1
  have hpow : R^(d+1) ≤ t^(2*N+1) :=
    (pow_le_pow_right₀ hR (Nat.add_le_add_right hN 1)).trans (pow_le_pow_left₀ hp.le ht.1.le _)
  have hf : R^(d+1) * Real.exp (-1) ≤ force q N t :=
    (mul_le_mul hpow hd (Real.exp_pos _).le (pow_nonneg ht0.le _)).trans
      (le_add_of_nonneg_left (mul_nonneg ht0.le (damping_pos _).le))
  rw [add_sub_cancel_left] at heq
  have he := (le_div_iff₀ (by positivity : 0 < (C*R^d)⁻¹)).mp (hf.trans_eq heq)
  calc
    _ = R^(d+1) * Real.exp (-1) * (C*R^d)⁻¹ := by rw [pow_succ]; field_simp
    _ ≤ _ := he.trans (sub_le_self _ (ha.potential_nonneg R))

theorem Growth.coercive (h : Growth q C d) (hq : Function.Odd q)
    (hz : ∀ B : ℝ, ∃ R, B ≤ R ∧ q R = 0) (hN : d ≤ 2*N) : Coercive (force q N) := by
  intro B
  have hC := zero_lt_one.trans_le h.constant
  obtain ⟨R,hR,hroot⟩ := hz (max 1 (B * C / Real.exp (-1) + 1))
  obtain ⟨hr,hr'⟩ := max_le_iff.mp hR
  have hlarge : B < R * Real.exp (-1) / C := by
    rw [lt_div_iff₀ hC,← div_lt_iff₀ (Real.exp_pos _)]
    linarith
  have hR0 := zero_lt_one.trans_le hr
  refine ⟨R + (C*R^d)⁻¹,fun x hx => ?_⟩
  have hpos : 0 ≤ R + (C*R^d)⁻¹ := by positivity
  have hm := (force_restoring h.diff.continuous N).potential_increasing.monotoneOn
    hpos (abs_nonneg x) hx
  have hh := hlarge.trans_le ((h.interval_lower hr hroot hN).trans hm)
  rcases le_total 0 x with h0 | h0
  · rwa [abs_of_nonneg h0] at hh
  · rwa [abs_of_nonpos h0,potential_even (force_odd hq N)] at hh

theorem score_roots (h : ∀ B : ℝ, ∃ s, B ≤ s ∧ K s = 1) :
    ∀ B : ℝ, ∃ R, B ≤ R ∧ score K R = 0 := by
  intro B
  obtain ⟨s,hs,hs'⟩ := h (B^2)
  refine ⟨Real.sqrt s,Real.le_sqrt_of_sq_le hs,?_⟩
  simp [score,Real.sq_sqrt ((sq_nonneg B).trans hs),hs']

theorem Model.infinite_case {f : Evolution ℂ} (h : Model f (force (score K) N))
    (hg : Growth (score K) C d) (hN : d ≤ 2*N)
    (hz : ∀ B : ℝ, ∃ s, B ≤ s ∧ K s = 1) : f.GAS :=
  h.gas_of_coercive (force_restoring hg.diff.continuous N)
    (hg.coercive (score_odd K) (score_roots hz) hN)

end Plane.Oscillator
