import Plane.FoliateDefs

/-!
# Counting exceptional contacts in foliation reduction

At a corner an invariant component contributes its tangential order
minus one. A non-invariant component contributes its normal order.
A single component contributes one extra unit. The last digit orders
transitions that preserve this sum.
-/
noncomputable section
namespace Plane.Foliate
open Resolve

def freeRank (i : Bool) (a : ℕ) := if i then 6*a+1 else 6*(a+1)+1

def rank (r i j : Bool) (a b : ℕ) :=
  if i then
    if j then 6*(a-1+(b-1)) + (if r && decide (a = 2) && decide (b = 2) then 3 else 0)
    else 6*(a-1+b)+4
  else if j then 6*(a+(b-1))+4 else 6*(a+b)+5

def special (A : Jet) := decide (A (1,1) 0 = A (0,2) 1)

def Hard (i : Bool) (a : ℕ) := if i then 2 ≤ a else 1 ≤ a

def Unresolved (i j : Bool) (a b d : ℕ) :=
  (i = true ∨ j = true → 0 < d) ∧ (i = true → j = true → 2 ≤ a ∧ 2 ≤ b)

def Fresh (i : Bool) (p d m : ℕ) :=
  if i then m = d ∧ p ≤ d+1 else m = d+1 ∧ p < d

theorem symmetric (r i j : Bool) (a b : ℕ) : rank r i j a b = rank r j i b a := by
  cases i <;> cases j <;> simp [rank,add_comm,and_comm,and_left_comm,and_assoc]

theorem Unresolved.symm {i j : Bool} {a b d : ℕ} (h : Unresolved i j a b d) :
    Unresolved j i b a d :=
  ⟨fun hh => h.1 hh.symm,fun hj hi => (h.2 hi hj).symm⟩

variable {i j k r t : Bool} {a b d p q m : ℕ}

theorem free_free (h : Hard i a) (hd : d ≤ a) (hu : Fresh k p d m)
    (hx : i = true → k = true → p ≤ d) :
    freeRank k p < freeRank i a ∨
      (freeRank k p = freeRank i a ∧ (2 ≤ m ∨ (i = false ∧ k = true ∧ m = 1))) := by
  cases i <;> cases k <;> simp [freeRank,Hard,Fresh] at * <;> omega

theorem free_corner (h : Hard i a) (hu : Fresh k p d m)
    (hq : q+m = a + if i then 1 else 0)
    (hc : k = true → i = true → 2 ≤ p ∧ 2 ≤ q)
    (hs : i = true → a = 2 → m = 1 → t = false) :
    rank t k i p q < freeRank i a := by
  cases i <;> cases k <;> cases t <;>
    simp [freeRank,Hard,Fresh,rank] at * <;> try split_ifs
  all_goals omega

theorem corner_free (ha : Unresolved i j a b d) (hx : d ≤ a) (hy : d ≤ b)
    (hu : Fresh k p d m) (hh : Hard k p)
    (hl : k = true → (i = true ∨ j = true) → p ≤ d)
    (hs : k = true → i = true → j = true → p < d)
    (hr : m = 3 → d = 2 → r = true) :
    freeRank k p < rank r i j a b := by
  cases i <;> cases j <;> cases k <;> cases r <;>
    simp [freeRank,Hard,Unresolved,Fresh,rank] at * <;> try split_ifs
  all_goals omega

theorem corner_corner (ha : Unresolved i j a b d) (hx : d ≤ a)
    (hu : Fresh k p d m) (hq : q+m = b + if j then 1 else 0)
    (hl : i = true → k = true → p ≤ d)
    (hc : k = true → j = true → 2 ≤ p ∧ 2 ≤ q) :
    rank t k j p q < rank r i j a b := by
  cases i <;> cases j <;> cases k <;>
    simp [Unresolved,Fresh,rank] at * <;> try split_ifs
  all_goals omega

end Plane.Foliate
