import Plane.BlowupAnalyticAxis

/-!
# Highest slope coefficients for the lifted vector field

Exactly one coefficient of the original homogeneous row contributes to
the term of degree d+1 in the tangential component. It also controls the
highest possible normal term at a non-invariant exceptional branch.
-/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet Finset Resolve

variable {A : Jet} {m d j : ℕ} {c : ℝ} {s : Bool}

theorem pull_top (A : Jet) (s : Bool) (c : ℝ) (d : ℕ) :
    pull s c A (d,d) = A (source s d d) := by
  rw [pull,sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_self d))]
  · simp
  intro i hi hne
  have hi' : i < d := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hne
  simp [Nat.choose_eq_zero_of_lt hi']

theorem tangent_top (A : Jet) (s : Bool) (c : ℝ) (d : ℕ) :
    numerator s c A (d,d+1) 1 = -(sign s * A (source s d d) (first s)) := by
  have hp : pull s c A (d,d+1) = 0 := pull_degree (by omega)
  simp [numerator,hp,pull_top]

theorem normal_coeff (A : Jet) (s : Bool) (c : ℝ) (d j : ℕ) :
    numerator s c A (d+1,j) 0 = sign s * pull s c A (d,j) (first s) := by
  simp [numerator]

theorem normal_bound (h : Leading (d+1) (numerator s c A)) (hj : d ≤ j) :
    numerator s c A (d+1,j) 0 = 0 := by
  rw [normal_coeff]
  rcases hj.eq_or_lt with rfl|hlt
  · rw [pull_top]
    have hu := congrFun (h.1 d (d+1) (by omega)) 1
    simpa [tangent_top] using hu
  · rw [pull_degree hlt]
    simp

theorem new_normal_iff (h : Leading m (numerator s c A)) (ho : Order A d) :
    (∀ j, divide m (numerator s c A) (0,j) 0 = 0) ↔ m = d := by
  rw [← h.transverse ho]
  constructor
  · exact fun ht => (exceptional_zero ..).mpr (fun j _ => by simpa [divide] using ht j)
  · intro ht j
    simpa [exceptional_coeff,divide] using
      (show numerator s c A (m,j) 0 = 0 by rw [← exceptional_coeff,ht,Polynomial.coeff_zero])

theorem old_coeff (A : Jet) (s : Bool) (m i : ℕ) :
    pull s 0 A (i+m,0) = A (if s then (0,i+m) else (i+m,0)) :=
  oldAxis A s m i

theorem old_tangent (A : Jet) (s : Bool) (m i : ℕ) :
    numerator s 0 A (i+(m+1),0) 0 =
      sign s * A (if s then (0,i+m) else (i+m,0)) (first s) := by
  rw [← Nat.add_assoc,normal_coeff,old_coeff]

theorem old_normal (A : Jet) (s : Bool) (m i : ℕ) :
    numerator s 0 A (i+m,0) 1 =
      sign s * A (if s then (0,i+m) else (i+m,0)) (second s) := by
  simp [numerator,old_coeff]

end Plane.Foliate
