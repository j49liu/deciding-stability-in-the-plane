import Plane.FoliateDefs
import Plane.FoliateAxisCoeff

/-!
# The contact order of a new exceptional branch

An invariant axis removes the highest tangential coefficient in the
chart omitting its direction. The other invariant axis forces a root
at slope zero. Away from that root the two improvements add.
-/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet Finset
open Resolve (Jet Order)

variable {A : Jet} {m d j a : ℕ} {c : ℝ} {s : Bool}

theorem new_inv_iff (h : Leading m (numerator s c A)) (ho : Order A d) :
    Inv (child A s c m) false ↔ m = d :=
  new_normal_iff h ho

theorem new_top_zero (hi : Inv A s) (c : ℝ) (d : ℕ) :
    numerator s c A (d,d+1) 1 = 0 := by
  have hh : source s d d = idx s d := by cases s <;> simp [source,idx]
  rw [tangent_top,hh,hi,mul_zero,neg_zero]

theorem old_root (hi : Inv A (!s)) (c : ℝ) (d : ℕ) :
    (exceptional s c A d 1).eval (-c) = 0 := by
  rw [exceptional_eval,neg_add_cancel,← Nat.zero_add d,old_normal]
  have he := hi d
  cases s <;> simp [idx,first,second] at he ⊢ <;> simp [he]

private theorem sole_term (hc : c ≠ 0) (hi : Inv A (!s)) (ha : a < d+2)
    (hh : numerator s c A (d,a) 1 ≠ 0) (hz : ∀ j < d+2, j ≠ a → numerator s c A (d,j) 1 = 0) :
    False := by
  have he := old_root hi c d
  rw [exceptional,Polynomial.eval_finsetSum,sum_eq_single_of_mem a (mem_range.mpr ha),
    Polynomial.eval_monomial] at he
  · exact (mul_ne_zero hh (pow_ne_zero _ (neg_ne_zero.mpr hc))) he
  · intro j hj hne
    rw [hz j (mem_range.mp hj) hne,map_zero,Polynomial.eval_zero]

theorem tangent_bound (h : Contact (child A s c d) false true a) :
    a ≤ d+1 ∧ (Inv A s → a ≤ d) ∧ (c ≠ 0 → Inv A (!s) → a ≤ d) ∧
      (c ≠ 0 → Inv A s → Inv A (!s) → a < d) := by
  have hh : numerator s c A (d,a) 1 ≠ 0 := by
    simpa [child,divide,idx,second] using h.high
  have hz (j : ℕ) (hj : j < a) : numerator s c A (d,j) 1 = 0 := by
    simpa [child,divide,idx,second] using h.low j hj
  have ha : a ≤ d+1 := le_of_not_gt fun he => hh (by rw [numerator_degree he];rfl)
  have hb (hi : Inv A s) : a ≤ d := by
    by_contra! ht
    exact hh (by rw [show a = d+1 by omega,new_top_zero hi])
  refine ⟨ha,hb,?_,?_⟩
  · intro hc hi
    by_contra! ht
    exact sole_term hc hi (by omega) hh (fun j hj hne => hz j (by omega))
  · intro hc hs hi
    have hb := hb hs
    by_contra! ht
    apply sole_term hc hi (by omega) hh
    intro j hj hne
    by_cases he : j < a
    · exact hz j he
    · rw [show j = d+1 by omega,new_top_zero hs]

theorem new_contact (h : Leading m (numerator s c A)) (ho : Order A d) :
    ∃ i a, Contact (child A s c m) false i a ∧
      (if i then m = d ∧ a ≤ d+1 ∧ (Inv A s → a ≤ d) ∧
        (c ≠ 0 → Inv A (!s) → a ≤ d) ∧ (c ≠ 0 → Inv A s → Inv A (!s) → a < d)
      else m = d+1 ∧ a < d) := by
  classical
  have hf := new_inv_iff h ho
  rcases h.adj_order ho with rfl|he
  · have hi := hf.mpr rfl
    have hx : ∃ j, child A s c m (0,j) 1 ≠ 0 := by
      obtain ⟨j,hj⟩ := h.divide
      refine ⟨j,fun hz => hj ?_⟩
      funext k
      fin_cases k
      · exact hi j
      · exact hz
    have ht : Contact (child A s c m) false true (Nat.find hx) :=
      ⟨iff_of_true rfl hi,fun j hj => by_contra (Nat.find_min hx hj),Nat.find_spec hx⟩
    exact ⟨true,_,ht,rfl,tangent_bound ht⟩
  · subst m
    have hi := hf.not.mpr (Nat.succ_ne_self d)
    have hx : ∃ j, child A s c (d+1) (0,j) 0 ≠ 0 := by
      by_contra! hh
      exact hi hh
    have ht : Contact (child A s c (d+1)) false false (Nat.find hx) :=
      ⟨iff_of_false (by decide) hi,fun j hj => by_contra (Nat.find_min hx hj),Nat.find_spec hx⟩
    have ha : Nat.find hx < d := by
      by_contra! he
      exact Nat.find_spec hx (by simpa [child,divide] using normal_bound h he)
    exact ⟨false,_,ht,rfl,ha⟩

/-- The inherited normal series is shifted by exactly the full
exceptional order. No assumption on the multiplicity of A is needed. -/
theorem retained_inv_iff (h : Leading m (numerator s 0 A)) :
    Inv (child A s 0 m) true ↔ Inv A (!s) := by
  have he (j : ℕ) : numerator s 0 A (j,0) 1 =
      sign s * A (idx (!s) j) (first (!s)) := by
    have he := old_normal A s 0 j
    cases s <;> simpa [idx,first,second] using he
  constructor
  · intro hi j
    refine (mul_eq_zero.mp ?_).resolve_left (sign_ne s)
    rw [← he]
    rcases lt_or_ge j m with hj|hj
    · rw [h.1 _ _ hj]
      rfl
    · rw [← Nat.sub_add_cancel hj]
      exact hi (j-m)
  · intro hi j
    change numerator s 0 A (j+m,0) 1 = 0
    rw [he,hi,mul_zero]

variable {i : Bool} {b : ℕ}

private theorem retained_eq (A : Jet) (s i : Bool) (b : ℕ) :
    numerator s 0 A (b + (if i then 1 else 0),0)
        (if i then second true else first true) =
      sign s * A (idx (!s) b) (if i then second (!s) else first (!s)) := by
  cases i
  · have he := old_normal A s 0 b
    cases s <;> simpa [idx,first,second] using he
  · have he := old_tangent A s 0 b
    cases s <;> simpa [idx,first,second] using he

private theorem retained_low (ht : Contact A (!s) i b)
    (hj : j < b + (if i then 1 else 0)) :
    numerator s 0 A (j,0) (if i then second true else first true) = 0 := by
  by_cases he : j < (if i then 1 else 0)
  · have hi : i = true := by cases i <;> simp_all
    have hz : j = 0 := by simp [hi] at he; omega
    simp [hi,hz,numerator,second]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt he)
    rw [retained_eq,ht.low k (by omega),mul_zero]

theorem retained_contact (h : Leading m (numerator s 0 A)) (ht : Contact A (!s) i b) :
    ∃ b', Contact (child A s 0 m) true i b' ∧
      b' + m = b + (if i then 1 else 0) := by
  have hh : numerator s 0 A (b + (if i then 1 else 0),0)
      (if i then second true else first true) ≠ 0 := by
    rw [retained_eq]
    exact mul_ne_zero (sign_ne s) ht.high
  have hm : m ≤ b + (if i then 1 else 0) :=
    le_of_not_gt fun he => hh (by rw [h.1 _ _ he];rfl)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' hm
  refine ⟨k,⟨ht.flag.trans (retained_inv_iff h).symm,?_,?_⟩,hk.symm⟩
  · intro j hj
    exact retained_low ht (show j+m < _ by omega)
  · rw [hk] at hh
    exact hh

end Plane.Foliate
