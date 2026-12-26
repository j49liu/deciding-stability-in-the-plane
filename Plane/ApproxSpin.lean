import Plane.ApproxArithmetic
import Plane.Speed

/-! # Cartesian bounds for a radial term plus rotation -/
noncomputable section
namespace Plane.Approx
open Euler.Net
open Escape (coords)

theorem Bounds.neg {f : ℕ → Pt → ℝ} (hf : Bounds f) : Bounds (fun e p => -f e p) := by
  obtain ⟨h,F,hF,hb⟩ := hf
  refine ⟨fun e => (h e).neg,F,hF,?_⟩
  intro e R n p hp
  change ‖iteratedFDeriv ℝ n (-f e) p‖ ≤ _
  simpa only [iteratedFDeriv_neg,Pi.neg_apply,norm_neg] using hb e R n p hp

theorem Bounds.rotate {f : ℕ → Pt → ℝ} (hf : Bounds f) (j : Fin 2) :
    Bounds (fun e p => coords (((f e p:ℂ) + Complex.I) * coords.symm p) j) := by
  have hx := coord_bounds 0
  have hy := coord_bounds 1
  fin_cases j
  · change Bounds (fun e p => (((f e p:ℂ) + Complex.I) * coords.symm p).re)
    simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,zero_add,one_mul]
    exact (hf.mul hx).sub hy
  · change Bounds (fun e p => (((f e p:ℂ) + Complex.I) * coords.symm p).im)
    simp only [Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,zero_add,one_mul]
    exact (hf.mul hy).add hx

end Plane.Approx
