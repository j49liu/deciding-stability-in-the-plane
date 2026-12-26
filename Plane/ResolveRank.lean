import Plane.ResolveGrowth

/-!
# A decreasing integer for real principalization

Suppose the residual pair dominates |x|^d |y|^e up to a constant.
Let a and b bound the orders on x = 0 and y = 0 when the corresponding
exponent is positive. The weighted sum a*d + b*e drops at every blow-up
of a residual zero. The proof allows a corner to persist.
-/
noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries BlowupJet Filter Topology

def axis (s : Bool) (i : ℕ) : Index := if s then (0,i) else (i,0)

def Contact (A : Jet) (s : Bool) (e b : ℕ) :=
  0 < e → ∃ i ≤ b, A (axis s i) ≠ 0

variable {A : Jet} {m d e a b : ℕ} {s : Bool} {c : ℝ}

theorem Contact.le (h : Contact A s e b) (ho : Order A m) (he : 0 < e) : m ≤ b := by
  obtain ⟨i,hi,hp⟩ := h he
  have hl := ho.le hp
  cases s <;> simp [axis] at hl <;> exact hl.trans hi

theorem Contact.weight (h : Contact A s e b) (ho : Order A m) : m*e ≤ b*e := by
  rcases e.eq_zero_or_pos with rfl|he
  · simp
  · exact Nat.mul_le_mul_right _ (h.le ho he)

theorem Contact.step (h : Contact A s e b) (ho : Order A m) (c : ℝ) :
    Contact (child A m s c) false (keep c e) (b-m) := by
  intro he
  have hc : c = 0 := by by_contra hn; simp [keep,hn] at he
  subst c
  obtain ⟨i,hi,hp⟩ := h (by simpa [keep] using he)
  have hl : m ≤ i := by
    have hh := ho.le hp
    cases s <;> simpa [axis] using hh
  refine ⟨i-m,Nat.sub_le_sub_right hi m,?_⟩
  change child A m s 0 (i-m,0) ≠ 0
  rw [oldAxis,Nat.sub_add_cancel hl]
  exact hp

theorem Order.contact (ho : Order A m) (s : Bool) (c : ℝ) (d : ℕ) :
    Contact (child A m s c) true d m := fun _ => ho.newAxis s c

theorem Order.decrease (ho : Order A m) (hz : A (0,0) = 0)
    (hd : Contact A (!s) d a) (he : Contact A s e b) (hp : 0 < d+e) (c : ℝ) :
    m*(d+e-m) + (b-m)*keep c e < a*d + b*e := by
  have hm := ho.pos hz
  have h₁ := hd.weight ho
  have h₂ := he.weight ho
  have h₃ : (b-m)*keep c e ≤ b*e - m*e := by
    rw [← Nat.sub_mul]
    exact Nat.mul_le_mul_left _ (by unfold keep; split <;> omega)
  have h₄ : m*(d+e-m) < m*(d+e) := Nat.mul_lt_mul_of_pos_left (by omega) hm
  rw [Nat.mul_add] at h₄
  omega

end Plane.Resolve
