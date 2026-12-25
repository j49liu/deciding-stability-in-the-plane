import Plane.ReturnCutoff

/-! # Cartesian cutoff coefficient in the smooth local construction -/

noncomputable section
namespace Plane.Cutoff
open Plane.Return.Cutoff

def Q (H : ℝ → ℝ → ℝ) (z : ℂ) : ℝ :=
  if z.im = 0 then 0 else d ((z.re/z.im)^2) * χ (1-H (z.re/z.im) (1/‖z‖^2))

def coeff (H : ℝ → ℝ → ℝ) (z : ℂ) : ℝ :=
  if z = 0 then 0 else d (1/‖z‖^2) * (Real.sin (1/‖z‖^2)^2 + Q H z)

def field (σ : ℝ) (H : ℝ → ℝ → ℝ) (z : ℂ) :=
  (((σ * coeff H z : ℝ) : ℂ) + Complex.I) * z

end Plane.Cutoff
