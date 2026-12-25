import Plane.FlowLocal
import Plane.FlowDerivative
import Plane.ReturnHyperbolic

/-! # Rational certificates for genuine returns of a planar flow

The parameter of a line is measured in units of its direction vector.
Multiplication by the conjugate direction gives horizontal and vertical
coordinates scaled by the same positive constant.
-/

noncomputable section
namespace Plane.Cycle
open Set Filter Topology Evolution
open scoped ComplexConjugate

abbrev Line := ℂ × ℂ
def move (l : Line) (r : ℝ) : Line := (l.1 + r*l.2,l.2)
def effect (f : Evolution ℂ) (l : Line) (t : ℝ) := (f.run l.1 t - l.1) * conj l.2
def H (f : Evolution ℂ) (l : Line) (t : ℝ) := (effect f l t).im
def D (f : Evolution ℂ) (l : Line) (t : ℝ) := (effect f l t).re
def speed (F : ℂ → ℂ) (v z : ℂ) := (F z * conj v).im

variable (f : Evolution ℂ) (F : ℂ → ℂ) (U : Set ℂ)

structure Window (a b : ℝ) (l : Line) : Prop where
  pos : 0 < a
  order : a < b
  base : l.1 ≠ 0
  direction : l.2 ≠ 0
  arc : ∀ t ∈ Icc 0 b, f.live l.1 t ∧ f.run l.1 t ∈ U
  start : H f l a < 0
  stop : 0 < H f l b
  normal : ∀ t ∈ Icc a b, 0 < speed F l.2 (f.run l.1 t)

def Shift (a b : ℝ) (positive : Bool) (l : Line) : Prop :=
  ∀ t ∈ Icc a b, f.live l.1 t ∧
    (H f l t ≠ 0 ∨ if positive then 0 < D f l t else D f l t < 0)

/-- The parameter endpoints may occur in either order. -/
structure Test (a b p q : ℝ) (l : Line) : Prop where
  window : ∀ r ∈ uIcc p q, Window f F U a b (move l r)
  left : Shift f a b false (move l p)
  right : Shift f a b true (move l q)

abbrev Pair := ℚ × ℚ
abbrev RationalLine := Pair × Pair
abbrev Code := RationalLine × ℚ × ℚ × ℚ × ℚ

def decode := Prod.map (Complex.equivRealProdCLM.symm ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) (Complex.equivRealProdCLM.symm ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ))

def Cert (k : Code) : Prop :=
  Test f F U k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 (decode k.1)

def Detected := ∃ k, Cert f F U k

def Inside (x : ℂ) := x ≠ 0 ∧ f.Returns x ∧ ∀ t ≥ 0, f.run x t ∈ U
def ExistsInside := ∃ x, Inside f U x

end Plane.Cycle
