import Plane.RadiusCertificate

/-! # Explicit constants for the small-disk lemma -/
noncomputable section
namespace Plane.RadiusRule

/-- The natural number C bounds constants and the leading coefficient
in the supplied growth estimates. One maximum depth n suffices for
any finite list of formulas. -/
theorem small_disk {C d n : ℕ} {U : ℝ} (hu : 1 ≤ U)
    {x : Z} (hx : ∀ i, (x i).im = 0) (p : Expr) (hn : p.height ≤ n)
    (hv : p.Valid x ((C:ℝ) * U^d)) :
    p.Every (fun q => ∀ w : Z,
      ‖w-x‖ < ((((C:ℝ)+2)*U) ^ (radiusPower d n))⁻¹ →
      AnalyticAt ℂ q.eval w ∧ ‖q.eval w - q.eval x‖ ≤ 1/4 ∧
      ‖q.eval w‖ ≤ (((C:ℝ)+2)*U)^(radiusPower d n) ∧
      ‖fderiv ℂ q.eval w‖ ≤ (((C:ℝ)+2)*U)^(derivativePower d n)) := by
  have hc : 2 ≤ ((C:ℝ)+2)*U := le_trans (by simp)
    (le_mul_of_one_le_right (by positivity) hu)
  have h₁ : (C:ℝ) ≤ ((C:ℝ)+2)*U :=
    le_trans (le_add_of_nonneg_right (by norm_num)) (le_mul_of_one_le_right (by positivity) hu)
  have h₂ : U ≤ ((C:ℝ)+2)*U := le_mul_of_one_le_left (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) C])
  have hb : (C:ℝ) * U^d ≤ (((C:ℝ)+2)*U)^(d+1) := by
    rw [pow_succ']
    exact mul_le_mul h₁ (pow_le_pow_left₀ (by linarith) h₂ _) (pow_nonneg (by linarith) _) (by linarith)
  exact (p.control hx hc hb hv hn).imp fun _ h _ hw => h.ball hc hw

def constants (z : ℕ × ℕ × ℕ) :=
  (z.1+2,radiusPower z.2.1 z.2.2,derivativePower z.2.1 z.2.2)

theorem constants_pr : Primrec constants := by
  have hp : Primrec (fun n : ℕ => (4:ℕ)^n) := by
    rw [Primrec.nat_iff]
    simpa [Nat.unpaired] using Nat.Primrec.pow.comp
      ((Nat.Primrec.const 4).pair Nat.Primrec.id)
  have hk : Primrec (fun z : ℕ × ℕ × ℕ => exponent z.2.1 z.2.2) :=
    Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp .snd))
      (hp.comp (Primrec.snd.comp .snd))
  exact (Primrec.nat_add.comp .fst (.const 2)).pair
    ((Primrec.nat_add.comp hk (.const 2)).pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) hk) (.const 6)))

end Plane.RadiusRule
