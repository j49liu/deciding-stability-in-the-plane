import Plane.Rational
import Plane.Taylor

/-! # Primitive-recursive rational numbers and finite tables
A code is a pair of unsigned numerators and a positive denominator.
The semantics are in ℂ, but the numbers represented are rational.
-/
noncomputable section
namespace Plane.Jet
open Scalar.Numeric

def readQ (c : QCode) : ℂ := (val c : ℂ)
def table (l : List QCode) (i : ℕ) := readQ (l.getD i (natQ 0))

def Exact {α : Type} [Primcodable α] (f : α → ℂ) :=
  ∃ g : α → QCode, Primrec g ∧ ∀ x, readQ (g x) = f x

theorem choose : Primrec₂ Nat.choose := by
  have h := Primrec.ite (c := fun x : ℕ × ℕ => x.2 ≤ x.1)
    (Primrec.nat_le.comp .snd .fst)
    (Primrec.nat_div.comp (Taylor.factorial_pr.comp .fst)
      (Primrec.nat_mul.comp (Taylor.factorial_pr.comp .snd)
        (Taylor.factorial_pr.comp (Primrec.nat_sub.comp .fst .snd)))) (.const 0)
  apply h.to₂.of_eq
  intro n k
  by_cases hk : k ≤ n
  · simp [hk,Nat.choose_eq_factorial_div_factorial hk]
  · simp [hk,Nat.choose_eq_zero_of_lt (not_le.mp hk)]

namespace Exact
variable {α β : Type} [Primcodable α] [Primcodable β] {f g : α → ℂ}

theorem comp (h : Exact f) {u : β → α} (hu : Primrec u) : Exact (fun b => f (u b)) := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨_,hc.comp hu,fun x => he _⟩

theorem nat {u : α → ℕ} (h : Primrec u) : Exact (fun x => (u x:ℂ)) :=
  ⟨_,natQ_pr.comp h,fun _ => by simp [readQ]⟩
theorem zero : Exact (fun _ : α => (0:ℂ)) :=
  ⟨_,.const (natQ 0),fun _ => by simp [readQ]⟩
theorem one : Exact (fun _ : α => (1:ℂ)) :=
  ⟨_,.const (natQ 1),fun _ => by simp [readQ]⟩

theorem get {l : α → List QCode} {i : α → ℕ} (hl : Primrec l) (hi : Primrec i) :
    Exact (fun x => table (l x) (i x)) :=
  ⟨_,(Primrec.list_getD (natQ 0)).comp hl hi,fun _ => rfl⟩

theorem add (h : Exact f) (k : Exact g) : Exact (fun a => f a + g a) := by
  obtain ⟨_,hf,he⟩ := h
  obtain ⟨_,hg,hh⟩ := k
  exact ⟨_,addQ_pr.comp hf hg,fun a => by dsimp only; rw [← he,← hh]; simp [readQ]⟩

theorem mul (h : Exact f) (k : Exact g) : Exact (fun a => f a * g a) := by
  obtain ⟨_,hf,he⟩ := h
  obtain ⟨_,hg,hh⟩ := k
  exact ⟨_,mulQ_pr.comp hf hg,fun a => by dsimp only; rw [← he,← hh]; simp [readQ]⟩

theorem neg (h : Exact f) : Exact (fun a => -f a) := by
  obtain ⟨_,hf,he⟩ := h
  exact ⟨_,negQ_pr.comp hf,fun a => by dsimp only; rw [← he]; simp [readQ]⟩

theorem inv (h : Exact f) : Exact (fun a => (f a)⁻¹) := by
  obtain ⟨_,hf,he⟩ := h
  exact ⟨_,invQ_pr.comp hf,fun a => by dsimp only; rw [← he]; simp [readQ]⟩

theorem branch {P : α → Prop} [DecidablePred P]
    (hp : PrimrecPred P) (h : Exact f) (k : Exact g) :
    Exact (fun a => if P a then f a else g a) := by
  obtain ⟨_,hf,he⟩ := h
  obtain ⟨_,hg,hh⟩ := k
  exact ⟨_,Primrec.ite hp hf hg,fun a => by by_cases hn : P a <;> simp [hn,he,hh]⟩

theorem sum {F : α → ℕ → ℂ} {b : α → ℕ} (hb : Primrec b)
    (h : Exact (fun x : α × ℕ => F x.1 x.2)) :
    Exact fun a => ∑ i ∈ Finset.range (b a), F a i := by
  obtain ⟨c,hc,he⟩ := h
  let d (a : α) (k : ℕ) : QCode := Nat.rec (motive := fun _ => QCode) (natQ 0) (fun n y => addQ y (c (a,n))) k
  have hd : Primrec₂ d := Primrec.nat_rec (.const _) (g := fun a p => addQ p.2 (c (a,p.1)))
    (addQ_pr.comp (Primrec.snd.comp .snd) (hc.comp
      (Primrec.fst.pair (Primrec.fst.comp .snd)))).to₂
  refine ⟨_,hd.comp .id hb,fun a => ?_⟩
  have hv (k : ℕ) : readQ (d a k) = ∑ i ∈ Finset.range k, F a i := by
    induction k with
    | zero => simp [d,readQ]
    | succ k ih =>
      change readQ (addQ (d a k) (c (a,k))) = _
      rw [Finset.sum_range_succ,← ih,← show readQ (c (a,k)) = F a k from he (a,k)]
      simp [readQ]
  exact hv _

theorem pow (h : Exact f) {b : α → ℕ} (hb : Primrec b) :
    Exact (fun a => f a ^ b a) := by
  obtain ⟨c,hc,he⟩ := h
  let d (a : α) (k : ℕ) : QCode := Nat.rec (motive := fun _ => QCode) (natQ 1) (fun _ y => mulQ y (c a)) k
  have hd : Primrec₂ d := Primrec.nat_rec (.const _) (g := fun a p => mulQ p.2 (c a))
    (mulQ_pr.comp (Primrec.snd.comp .snd) (hc.comp .fst)).to₂
  refine ⟨_,hd.comp .id hb,fun a => ?_⟩
  have hv (k : ℕ) : readQ (d a k) = f a ^ k := by
    induction k with
    | zero => simp [d,readQ]
    | succ k ih =>
      change readQ (mulQ (d a k) (c a)) = _
      rw [pow_succ,← ih,← he]
      simp [readQ]
  exact hv _

end Exact
end Plane.Jet
