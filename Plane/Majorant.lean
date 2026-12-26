import Plane.RadiusRule

/-!
# Polynomial bounds on shrinking complex neighborhoods

A single exponent for all parameters controls center values, the radius of
holomorphy, and the change from the center. The centers need not form
a compact set. Each sine step requires a real value at its center.
-/

noncomputable section
namespace Plane.Tame
open Set Metric

abbrev Z := Fin 2 → ℂ

variable {α : Type}

def Family (D : Set α) (U : α → ℝ) (I : α → Z) (f : α → Z → ℂ) :=
  ∃ k : ℕ, ∀ x ∈ D, RadiusRule.Control (I x) (U x) k (f x)

variable {D : Set α} {U : α → ℝ} {I : α → Z} {f g : α → Z → ℂ}

variable (hu : ∀ x ∈ D, 2 ≤ U x)
include hu

theorem family_parameter {a : α → ℂ} (ha : ∃ k : ℕ, ∀ x ∈ D, ‖a x‖ ≤ U x ^ k) :
    Family D U I (fun x _ => a x) := by
  obtain ⟨k,hk⟩ := ha
  exact ⟨k,fun x hx => RadiusRule.Control.const (hu x hx) (hk x hx)⟩

theorem family_const (a : ℂ) : Family D U I (fun _ _ => a) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ‖a‖ (by norm_num : (1:ℝ) < 2)
  exact family_parameter hu ⟨k,fun x hx => hk.le.trans (pow_le_pow_left₀ (by norm_num) (hu x hx) _)⟩

theorem family_coord (i : Fin 2) (hi : ∃ k : ℕ, ∀ x ∈ D, ‖I x i‖ ≤ U x ^ k) :
    Family D U I (fun _ w => w i) := by
  obtain ⟨k,hk⟩ := hi
  exact ⟨k,fun x hx => RadiusRule.Control.coord (hu x hx) _ (hk x hx)⟩

theorem Family.add (hf : Family D U I f) (hg : Family D U I g) :
    Family D U I (fun x w => f x w + g x w) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l+1,fun x hx => (hk x hx).add (hu x hx) (hl x hx)⟩

theorem Family.mul (hf : Family D U I f) (hg : Family D U I g) :
    Family D U I (fun x w => f x w * g x w) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l+2,fun x hx => (hk x hx).mul (hu x hx) (hl x hx)⟩

theorem Family.neg (hf : Family D U I f) : Family D U I (fun x w => -f x w) := by
  simpa using Family.mul hu (family_const hu (-1)) hf

theorem Family.sub (hf : Family D U I f) (hg : Family D U I g) :
    Family D U I (fun x w => f x w - g x w) := by
  simpa only [sub_eq_add_neg] using Family.add hu hf (Family.neg hu hg)

theorem Family.pow (hf : Family D U I f) (n : ℕ) : Family D U I (fun x w => f x w ^ n) := by
  induction n with
  | zero => simpa using (family_const (I := I) hu 1)
  | succ n ih => simpa only [pow_succ] using Family.mul hu ih hf


theorem Family.sin (hf : Family D U I f) (hr : ∀ x ∈ D, (f x (I x)).im = 0) :
    Family D U I (fun x w => Complex.sin (f x w)) := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k+2,fun x hx => (hk x hx).sin (hu x hx) (hr x hx)⟩

theorem Family.inv (hf : Family D U I f)
    (hl : ∃ m : ℕ, ∀ x ∈ D, (U x ^ m)⁻¹ ≤ ‖f x (I x)‖) :
    Family D U I (fun x w => (f x w)⁻¹) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨m,hm⟩ := hl
  exact ⟨k+m+m+1,fun x hx => (hk x hx).inv (hu x hx) (hm x hx)⟩

end Plane.Tame
