import Plane.TaylorJumpRules

/-!
# Finite dependence on positive answers

A successful query can be justified by finitely many positive
subqueries. The same list suffices for any predicate that accepts them.
-/

namespace Plane.Jump

def FiniteUse {β : Type} (P : (β → Prop) → Prop) :=
  ∀ Y, P Y → ∃ L : List β, (∀ q ∈ L, Y q) ∧ ∀ Z : β → Prop, (∀ q ∈ L, Z q) → P Z

variable {α β : Type} {P Q : (β → Prop) → Prop}

theorem FiniteUse.mono (h : FiniteUse P) {Y Z : β → Prop}
    (he : ∀ q, Y q → Z q) : P Y → P Z := by
  intro hy
  obtain ⟨L,hl,hh⟩ := h Y hy
  exact hh Z (fun q hq => he q (hl q hq))

theorem FiniteUse.const (p : Prop) : FiniteUse (fun _ : β → Prop => p) :=
  fun _ h => ⟨[],by simp,fun _ _ => h⟩

theorem FiniteUse.use (x : β) : FiniteUse (fun Y => Y x) :=
  fun _ h => ⟨[x],by simpa using h,fun _ ht => ht x (by simp)⟩

theorem FiniteUse.both (hp : FiniteUse P) (hq : FiniteUse Q) :
    FiniteUse (fun Y => P Y ∧ Q Y) := by
  rintro Y ⟨hp',hq'⟩
  obtain ⟨L,hl,hh⟩ := hp Y hp'
  obtain ⟨M,hm,hi⟩ := hq Y hq'
  refine ⟨L ++ M,fun x hx => (List.mem_append.mp hx).elim (hl x) (hm x),fun Z hz => ?_⟩
  exact ⟨hh Z (fun q hq => hz q (List.mem_append.mpr (.inl hq))),
    hi Z (fun q hq => hz q (List.mem_append.mpr (.inr hq)))⟩

theorem FiniteUse.either (hp : FiniteUse P) (hq : FiniteUse Q) :
    FiniteUse (fun Y => P Y ∨ Q Y) := by
  rintro Y (h|h)
  · obtain ⟨L,hl,hh⟩ := hp Y h
    exact ⟨L,hl,fun Z hz => .inl (hh Z hz)⟩
  obtain ⟨L,hl,hh⟩ := hq Y h
  exact ⟨L,hl,fun Z hz => .inr (hh Z hz)⟩

theorem FiniteUse.exists {R : (β → Prop) → α → Prop}
    (h : ∀ x, FiniteUse (fun Y => R Y x)) : FiniteUse (fun Y => ∃ x, R Y x) := by
  rintro Y ⟨x,hx⟩
  obtain ⟨L,hl,hh⟩ := h x Y hx
  exact ⟨L,hl,fun Z hz => ⟨x,hh Z hz⟩⟩

theorem FiniteUse.of_eq (h : FiniteUse P) (he : ∀ Y, P Y ↔ Q Y) : FiniteUse Q :=
  (funext fun Y => propext (he Y) : P = Q) ▸ h

theorem FiniteUse.list {R : (β → Prop) → α → Prop}
    (h : ∀ x, FiniteUse (fun Y => R Y x)) (w : List α) :
    FiniteUse (fun Y => ∀ x ∈ w, R Y x) := by
  induction w with
  | nil => exact (FiniteUse.const True).of_eq fun _ => by simp
  | cons x xs ih => exact ((h x).both ih).of_eq fun _ => by simp

theorem FiniteUse.all {R : (β → Prop) → ℕ → Prop}
    (h : ∀ x, FiniteUse (fun Y => R Y x)) (n : ℕ) :
    FiniteUse (fun Y => ∀ x < n, R Y x) :=
  (FiniteUse.list h (List.range n)).of_eq fun _ => by simp

theorem FiniteUse.bool {R : (β → Prop) → Bool → Prop}
    (h : ∀ x, FiniteUse (fun Y => R Y x)) : FiniteUse (fun Y => ∀ x, R Y x) :=
  ((h false).both (h true)).of_eq fun _ => by simp

end Plane.Jump
