import Mathlib

/-!
# Arithmetic and sine formulas with bounded reciprocals

A magnitude certificate is needed only for the leaves and the
reciprocal operations. Subtraction can be written using addition and
the constant −1.
-/
noncomputable section
namespace Plane.RadiusRule

inductive Expr where
  | const (c : ℝ)
  | coord (i : Fin 2)
  | add (p q : Expr)
  | mul (p q : Expr)
  | sin (p : Expr)
  | inv (p : Expr)

namespace Expr

def eval : Expr → (Fin 2 → ℂ) → ℂ
  | const c, _ => c
  | coord i, x => x i
  | add p q, x => p.eval x + q.eval x
  | mul p q, x => p.eval x * q.eval x
  | sin p, x => Complex.sin (p.eval x)
  | inv p, x => (p.eval x)⁻¹

def height : Expr → ℕ
  | const _ | coord _ => 0
  | add p q | mul p q => max p.height q.height + 1
  | sin p | inv p => p.height + 1

def Valid (x : Fin 2 → ℂ) (B : ℝ) : Expr → Prop
  | const c => ‖(c : ℂ)‖ ≤ B
  | coord i => ‖x i‖ ≤ B
  | add p q | mul p q => Valid x B p ∧ Valid x B q
  | sin p => Valid x B p
  | inv p => Valid x B p ∧ p.eval x ≠ 0 ∧ ‖(p.eval x)⁻¹‖ ≤ B

/-- The property holds at the root and all descendants. -/
def Every (P : Expr → Prop) : Expr → Prop
  | const c => P (const c)
  | coord i => P (coord i)
  | add p q => P (add p q) ∧ Every P p ∧ Every P q
  | mul p q => P (mul p q) ∧ Every P p ∧ Every P q
  | sin p => P (sin p) ∧ Every P p
  | inv p => P (inv p) ∧ Every P p

theorem Every.root {P : Expr → Prop} {p : Expr} (h : p.Every P) : P p := by
  cases p <;> first | exact h | exact h.1

theorem Every.imp {P Q : Expr → Prop} {p : Expr} (h : p.Every P) (he : ∀ q, P q → Q q) :
    p.Every Q := by
  induction p with
  | const | coord => exact he _ h
  | add _ _ ih ik | mul _ _ ih ik => exact ⟨he _ h.1,ih h.2.1,ik h.2.2⟩
  | inv _ ih | sin _ ih => exact ⟨he _ h.1,ih h.2⟩

theorem real {x : Fin 2 → ℂ} (hx : ∀ i, (x i).im = 0) (p : Expr) :
    (p.eval x).im = 0 := by
  induction p with
  | const c => simp [eval]
  | coord i => exact hx i
  | add p q ih ik | mul p q ih ik => simp [eval,ih,ik]
  | sin p ih =>
    have he : p.eval x = ((p.eval x).re : ℂ) := by apply Complex.ext <;> simp [ih]
    rw [eval,he,← Complex.ofReal_sin,Complex.ofReal_im]
  | inv p ih => simp [eval,Complex.inv_im,ih]

end Expr

/-- For a bound C U^d at the leaves and inverses, use
u = (C+2)U and exponent (d+1)4^n at height n. -/
def exponent (d n : ℕ) := (d+1)*4^n
def radiusPower (d n : ℕ) := exponent d n + 2
def derivativePower (d n : ℕ) := 2*exponent d n + 6

theorem exponent_pos (d n : ℕ) : 0 < exponent d n := by unfold exponent; positivity
theorem exponent_succ (d n : ℕ) : exponent d (n+1) = 4*exponent d n := by
  unfold exponent
  rw [pow_succ]
  ring

theorem exponent_le {d i n : ℕ} (hi : i ≤ n) : exponent d i ≤ exponent d n := by
  unfold exponent
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)

end Plane.RadiusRule
