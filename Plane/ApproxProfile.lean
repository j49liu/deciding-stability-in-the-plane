import Plane.ReturnDamping

/-! # A primitive recursive bound on the interpolation profile in a complex tube -/
namespace Plane.Approx
open Interpolation Interpolation.Majorant

private theorem damping_linear {U : ℝ} (hU : 128 ≤ U) :
    Gevrey.damping (1/4) U ≤ Real.exp (-U) := by
  have he := Real.pow_div_factorial_le_exp (1/4*U) (by linarith) 2
  norm_num [Nat.factorial] at he
  unfold Gevrey.damping
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ U by linarith)]

theorem profile_growth {R : ℕ → ℕ → Prop} (w : Interpolation.Schedule R) :
    ∃ C : ℕ → ℕ, Primrec C ∧ ∀ (e : ℕ) (t : ℝ), 0 ≤ t →
      ∀ z : ℂ, ‖z - (t:ℂ)‖ ≤ 1/4 →
        ‖Interpolation.extension w e z‖ ≤ (C e:ℝ) * Real.exp (1-t) := by
  let N (e : ℕ) := dampingThreshold e + 128
  let K (e : ℕ) := profileSize e (N e) + N e
  have hn : Primrec N := Primrec.nat_add.comp dampingThreshold_pr (.const 128)
  have hk : Primrec K := Primrec.nat_add.comp (profileSize_pr.comp .id hn) hn
  refine ⟨fun e => 4 ^ K e, (pow_pr 4).comp hk, fun e t ht z hz => ?_⟩
  have hb : ‖extension w e z‖ ≤ Real.exp ((K e:ℝ) + (1-t)) := by
    by_cases hl : (N e:ℝ) ≤ t + 1
    · have hu : (dampingThreshold e : ℝ) + 128 ≤ t + 1 := by simpa [N] using hl
      have h₀ := Nat.cast_nonneg (α := ℝ) (dampingThreshold e)
      have h₁ := damping_of_large w e (U := t+1) (by linarith) (z := z) (by simpa using hz)
      exact (h₁.trans (damping_linear (by linarith))).trans
        (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (K e)]))
    · have hnorm : ‖z‖ ≤ N e := by
        have ha : ‖z‖ ≤ ‖z - (t:ℂ)‖ + ‖(t:ℂ)‖ := by
          simpa using norm_add_le (z - (t:ℂ)) (t:ℂ)
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at ha
        linarith
      refine (extension_le w e hnorm).trans (Real.exp_le_exp.mpr ?_)
      unfold K
      rw [Nat.cast_add]
      linarith
  rw [Real.exp_add] at hb
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact hb.trans (mul_le_mul_of_nonneg_right (exp_nat _) (Real.exp_pos _).le)

end Plane.Approx
