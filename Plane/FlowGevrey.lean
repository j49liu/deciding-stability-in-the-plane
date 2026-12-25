import Mathlib

/-!
# Gevrey bounds from double-exponential damping

These estimates take the Cauchy bound on derivatives as input. The
proof uses a term of the exponential series twice and avoids Stirling's
formula. For each prescribed order σ > 1 the constants are explicit
once a suitable integer exponent has been chosen.
-/

open Real Filter Topology

namespace Plane.Gevrey

noncomputable def scale (c : ℝ) (p : ℕ) := c^(p+1) / (p.factorial : ℝ)

noncomputable def damping (c u : ℝ) := Real.exp (-c * Real.exp (c*u))

theorem scale_pos {c : ℝ} (hc : 0 < c) (p : ℕ) : 0 < scale c p := by
  unfold scale
  positivity

theorem damping_le {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (p : ℕ) :
    damping c u ≤ Real.exp (-(scale c p * u^p)) := by
  unfold damping
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_le_neg_iff]
  calc
    _ = c * ((c*u)^p / (p.factorial : ℝ)) := by
      unfold scale
      rw [pow_succ,mul_pow]
      ring1
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) _) hc.le

/-- Every fixed polynomial growth factor tends to zero after damping. -/
theorem flat_bound {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Tendsto (fun u => u^m * damping c u) atTop (𝓝 0) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) _ (scale_pos hc 1)
  simp only [Real.rpow_natCast,neg_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    unfold damping
    positivity
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu m)
    simpa only [pow_one] using damping_le hc hu 1

private theorem factorial_bound {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (p n : ℕ) :
    u^(p*(n+1)) * Real.exp (-(a*u^p)) ≤
      (max 1 (2/a))^(n+1) * (n.factorial : ℝ) := by
  have hn : (n:ℝ)+1 ≤ 2^(n+1) := by
    have h : n+1 ≤ 2^(n+1) := Nat.le_trans (Nat.lt_two_pow_self (n := n)) (by
      exact Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
    exact_mod_cast h
  have hb : ((a*u^p)^(n+1)) / Real.exp (a*u^p) ≤ ((n+1).factorial : ℝ) := by
    rw [div_le_iff₀ (Real.exp_pos _),mul_comm _ (Real.exp (a*u^p))]
    exact (div_le_iff₀ (by positivity)).mp
      (Real.pow_div_factorial_le_exp (a*u^p) (by positivity) (n+1))
  have h : (a*u^p)^(n+1) / Real.exp (a*u^p) ≤ 2^(n+1) * (n.factorial : ℝ) := by
    refine hb.trans ?_
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  calc
    _ ≤ (2/a)^(n+1) * (n.factorial : ℝ) := by
      rw [Real.exp_neg,div_pow,pow_mul]
      rw [mul_pow] at h
      field_simp at h ⊢
      exact h
    _ ≤ _ := by gcongr; exact le_max_right _ _


theorem powers_bound {c u σ : ℝ} {L d p : ℕ} (hc : 0 < c) (hu : 1 ≤ u)
    (hp : 0 < p) (hlarge : L+d ≤ p) (hσ : (L:ℝ)+d ≤ (σ-1)*p) (n : ℕ) :
    u^(L*n+d) * damping c u ≤
      (max 1 (2/scale c p))^(n+1) * (n.factorial : ℝ)^(σ-1) := by
  have hu0 := zero_le_one.trans hu
  let a := scale c p
  let B := max 1 (2/a)
  let W := Real.exp (-(a*u^p))
  have ha : 0 < a := scale_pos hc p
  have hB : 1 ≤ B := le_max_left _ _
  have hW : 0 < W := Real.exp_pos _
  have hW1 : W ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hfac : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hbound : u^(p*(n+1)) * W ≤ B^(n+1) * (n.factorial : ℝ) :=
    factorial_bound ha hu0 _ _
  have hexp : L*n+d ≤ (L+d)*(n+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
    omega
  have hbase : u^(L*n+d) * damping c u ≤ u^((L+d)*(n+1)) * W :=
    mul_le_mul (pow_le_pow_right₀ hu hexp) (damping_le hc hu0 p)
      (Real.exp_pos _).le (by positivity)
  apply hbase.trans
  refine le_of_pow_le_pow_left₀ hp.ne' (by positivity) ?_
  calc
    _ ≤ (u^(p*(n+1)) * W)^(L+d) := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,
        show (L+d)*(n+1)*p = p*(n+1)*(L+d) by ring1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hW.le hW1 hlarge)
        (by positivity)
    _ ≤ (B^(n+1) * (n.factorial : ℝ))^(L+d) :=
      pow_le_pow_left₀ (by positivity) hbound _
    _ ≤ _ := by
      rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (n.factorial:ℝ))]
      refine mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ hB) hlarge) ?_ (by positivity)
        (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hfac (by simpa using hσ)

theorem all_orders {c C σ : ℝ} (hc : 0 < c) (hC : 0 < C) (hσ : 1 < σ)
    (L d : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (u : ℝ), 1 ≤ u →
      C^(n+1) * (n.factorial : ℝ) * u^(L*n+d) * damping c u ≤
        A^(n+1) * (n.factorial : ℝ)^σ := by
  obtain ⟨p,hp⟩ := exists_nat_gt (max ((L:ℝ)+d) (((L:ℝ)+d)/(σ-1)))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hp
  have hp' : L + d < p := by exact_mod_cast h1
  have hp0 : 0 < p := by omega
  have he := (div_lt_iff₀ (sub_pos.mpr hσ)).mp h2
  rw [mul_comm] at he
  refine ⟨C * max 1 (2/scale c p), by positivity, fun n u hu => ?_⟩
  have hh := powers_bound (L := L) (d := d) (p := p) hc hu hp0 hp'.le he.le n
  rw [mul_assoc _ (u^_) (damping _ _)]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C^(n+1) * (n.factorial:ℝ))).trans ?_
  rw [mul_pow,show σ = σ-1+1 by ring1]
  rw [Real.rpow_add (by positivity),Real.rpow_one,add_sub_cancel_right]
  exact le_of_eq (by ring1)


/-- Cauchy estimates at every order yield a single constant for the
whole derivative sequence in each Gevrey class. -/
theorem cauchy_to_gevrey {α : Type*} {U : α → ℝ} {D : ℕ → α → ℝ}
    {c C : ℝ} {L d : ℕ} (hc : 0 < c) (hC : 0 < C) (hu : ∀ x, 1 ≤ U x)
    (h : ∀ n x, D n x ≤ C^(n+1) * (n.factorial : ℝ) * U x^(L*n+d) * damping c (U x)) :
    ∀ σ : ℝ, 1 < σ → ∃ A : ℝ, 0 < A ∧ ∀ n x,
      D n x ≤ A^(n+1) * (n.factorial : ℝ)^σ := by
  intro σ hσ
  obtain ⟨A,hA,hs⟩ := all_orders hc hC hσ L d
  exact ⟨A,hA,fun n x => (h n x).trans (hs n (U x) (hu x))⟩

theorem vanishes_at_boundary {α : Type*} {U D : α → ℝ} {l : Filter α}
    {c C : ℝ} {m : ℕ} (hc : 0 < c)
    (hu : Tendsto U l atTop) (h : ∀ᶠ x in l, |D x| ≤ C * U x^m * damping c (U x)) :
    Tendsto D l (𝓝 0) := by
  have ht := (flat_bound hc m).comp hu
  have hlim : Tendsto (fun x => C * U x^m * damping c (U x)) l (𝓝 0) := by
    simpa only [Function.comp_def,mul_assoc,mul_zero] using ht.const_mul C
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using h) hlim

end Plane.Gevrey
