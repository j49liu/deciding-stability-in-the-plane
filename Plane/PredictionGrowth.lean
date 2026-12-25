import Plane.FocusDefs
import Plane.Gaussian
import Plane.JointExp

/-! # Smooth flat extension of the two prediction scores -/
noncomputable section
namespace Plane.Return.Focus
open Function Set Real Escape Evolution
open scoped ContDiff

theorem reciprocal_growth {f : ℂ → ℝ} (hf : HasTemperateGrowth f) (h : ∀ x, 1 ≤ f x) :
    HasTemperateGrowth (fun x => (f x)⁻¹) := by
  have hr : range f ⊆ Ici 1 := by rintro _ ⟨x,rfl⟩; exact h x
  have hc (x : ℝ) (hx : x ∈ Ici (1:ℝ)) : ContDiffAt ℝ ∞ Inv.inv x :=
    contDiffAt_id.inv (show x ≠ 0 from (zero_lt_one.trans_le hx).ne')
  refine HasTemperateGrowth.comp' (g := Inv.inv) hr (uniqueDiffOn_Ici 1)
    (fun x hx => (hc x hx).contDiffWithinAt) ?_ hf
  intro N
  refine ⟨0,N.factorial,by positivity,fun n hn x hx => ?_⟩
  rw [pow_zero,mul_one,norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 1) ((hc x hx).of_le (by exact_mod_cast le_top)) hx,
    iteratedDeriv_eq_iterate,iter_deriv_inv,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,
    one_pow,one_mul,Real.norm_natCast,norm_zpow,Real.norm_of_nonneg (zero_le_one.trans hx)]
  exact (mul_le_of_le_one_right (by positivity)
    (zpow_le_one_of_nonpos₀ hx (by omega))).trans (by exact_mod_cast Nat.factorial_le hn)

theorem sine_growth {f : ℕ → Pt → ℝ} (hf : Sine f) (e : ℕ) {u : ℂ → ℝ}
    (hu : HasTemperateGrowth u) : HasTemperateGrowth (fun z => f e (fun _ => u z)) := by
  induction hf with
  | const => exact .const _
  | param => exact .const _
  | coord i => exact hu
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂
  | sin _ _ h => exact Real.hasTemperateGrowth_sin.comp h

def diffSq (z : ℂ) := z.re^2-z.im^2

theorem diff_growth : HasTemperateGrowth diffSq :=
  (Complex.reCLM.hasTemperateGrowth.pow 2).sub (Complex.imCLM.hasTemperateGrowth.pow 2)

theorem inv_arg (z : ℂ) : diffSq (invPoint z) = arg z := by
  rw [diffSq,invPoint_def,arg,T]
  simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,one_div]
  ring

theorem inv_sq (z : ℂ) : ‖invPoint z‖^2 = T z := by
  rw [invPoint_norm,T,inv_pow,one_div]

end Plane.Return.Focus
