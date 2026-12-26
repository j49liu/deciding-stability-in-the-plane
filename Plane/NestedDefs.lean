import Mathlib

/-! # Nesting of two planar cycles about the origin -/
namespace Plane.Return

/-- The component of the complement that contains the origin. -/
def inside (A : Set ℂ) : Set ℂ := connectedComponentIn Aᶜ 0

/-- The two cycles avoid the origin and have bounded origin components.
The first cycle and its origin component lie strictly inside the second. -/
structure Nested (A B : Set ℂ) : Prop where
  disjoint : Disjoint A B
  inner_ne : 0 ∉ A
  outer_ne : 0 ∉ B
  inner_bounded : Bornology.IsBounded (inside A)
  outer_bounded : Bornology.IsBounded (inside B)
  contained : A ⊆ inside B
  strict : inside A ⊂ inside B

end Plane.Return
