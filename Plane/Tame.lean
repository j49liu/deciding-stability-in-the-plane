import Plane.Majorant

/-! # Polynomial bounds on shrinking neighborhoods for one analytic function -/
noncomputable section
namespace Plane.Tame
open Set Metric

def Good (D : Set ℂ) (U : ℂ → ℝ) (I : ℂ → Z) (f : Z → ℂ) :=
  Family D U I (fun _ => f)

variable {D : Set ℂ} {U : ℂ → ℝ} {I : ℂ → Z} {f g : Z → ℂ}
variable (hu : ∀ x ∈ D, 2 ≤ U x)
include hu

theorem good_const (a : ℂ) : Good D U I (fun _ => a) := family_const hu a

theorem good_coord (i : Fin 2) (hi : ∃ k : ℕ, ∀ x ∈ D, ‖I x i‖ ≤ U x ^ k) :
    Good D U I (fun w => w i) := family_coord hu i hi

theorem Good.add (hf : Good D U I f) (hg : Good D U I g) :
    Good D U I (fun w => f w + g w) := Family.add hu hf hg

theorem Good.mul (hf : Good D U I f) (hg : Good D U I g) :
    Good D U I (fun w => f w * g w) := Family.mul hu hf hg

theorem Good.neg (hf : Good D U I f) : Good D U I (fun w => -f w) := Family.neg hu hf

theorem Good.sub (hf : Good D U I f) (hg : Good D U I g) :
    Good D U I (fun w => f w - g w) := Family.sub hu hf hg

theorem Good.pow (hf : Good D U I f) (n : ℕ) : Good D U I (fun w => f w ^ n) := Family.pow hu hf n

theorem Good.sin (hf : Good D U I f) (hr : ∀ x ∈ D, (f (I x)).im = 0) :
    Good D U I (fun w => Complex.sin (f w)) := Family.sin hu hf hr

theorem Good.inv (hf : Good D U I f)
    (hl : ∃ m : ℕ, ∀ x ∈ D, (U x ^ m)⁻¹ ≤ ‖f (I x)‖) :
    Good D U I (fun w => (f w)⁻¹) := Family.inv hu hf hl

end Plane.Tame
