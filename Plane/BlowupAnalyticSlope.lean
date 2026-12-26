import Plane.BlowupAnalytic
import Plane.ResolveOrder

/-!
# Polynomial restrictions of the adjugate on an exceptional line

The coefficient of each power of u is a polynomial in the slope.
Changing the center translates that polynomial. In particular the first
nonzero row is independent of the center chosen in the same chart.
-/

noncomputable section
namespace Plane.BlowupJet
open Euler.Net AlgebraicSeries Finset Polynomial

variable (s : Bool) (c : ℝ) (A : Index → Pt) (m : ℕ)

def exceptional (k : Fin 2) : Polynomial ℝ :=
  ∑ j ∈ range (m+2), monomial j (numerator s c A (m,j) k)

theorem exceptional_coeff (k : Fin 2) (j : ℕ) :
    (exceptional s c A m k).coeff j = numerator s c A (m,j) k := by
  by_cases hj : j < m+2
  · simp [exceptional,finsetSum_coeff,coeff_monomial,hj]
  have h : numerator s c A (m,j) = 0 := numerator_degree (by omega)
  simp [exceptional,finsetSum_coeff,coeff_monomial,hj,h]

theorem exceptional_degree (k : Fin 2) :
    (exceptional s c A m k).natDegree ≤ m+1 := by
  apply natDegree_sum_le_of_forall_le
  exact fun i hi => (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hi))

private theorem shifted_power (v : ℝ) {n i : ℕ} (h : i < n) :
    ∑ j ∈ range n, (i.choose j:ℝ)*c^(i-j)*v^j = (v+c)^i := by
  rw [add_pow]
  refine (sum_subset (range_mono h) ?_).symm.trans ?_
  · intro j _ hj
    have : i < j := by simp at hj;omega
    simp [Nat.choose_eq_zero_of_lt this]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem shifted_pull (v : ℝ) {n : ℕ} (h : m < n) (i : Fin 2) :
    ∑ j ∈ range n, pull s c A (m,j) i * v^j = pull s (v+c) A (m,0) i := by
  simp only [pull,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Nat.choose_zero_right,Nat.cast_one,
    one_mul,Nat.sub_zero,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [← shifted_power c v (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hl)) h),sum_mul]
  exact sum_congr rfl fun j _ => by ring

private theorem shifted_next (v : ℝ) (i : Fin 2) :
    ∑ j ∈ range (m+2), (if j = 0 then 0 else pull s c A (m,j-1) i)*v^j =
      v * pull s (v+c) A (m,0) i := by
  rw [sum_range_succ',← shifted_pull s c A m v (Nat.lt_succ_self m) i,mul_sum]
  simp only [ite_true,zero_mul,add_zero,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  exact sum_congr rfl fun j _ => by rw [pow_succ]; ring

theorem exceptional_eval (k : Fin 2) (v : ℝ) :
    (exceptional s c A m k).eval v = numerator s (v+c) A (m,0) k := by
  rw [exceptional,eval_finsetSum]
  simp only [eval_monomial]
  rcases (show k = 0 ∨ k = 1 by fin_cases k <;> decide) with rfl|rfl
  · by_cases hm : m = 0
    · simp [numerator,hm]
    simp only [numerator,Matrix.cons_val_zero,hm,ite_false,mul_assoc,← mul_sum]
    rw [shifted_pull s c A (m-1) v (n := m+2) (by omega)]
  · simp only [numerator,Matrix.cons_val_one,Matrix.cons_val_zero,ite_true,sub_zero,mul_assoc,← mul_sum,
      sub_mul,sum_sub_distrib]
    rw [shifted_next,shifted_pull s c A m v (n := m+2) (by omega),
      shifted_pull s c A m v (n := m+2) (by omega)]
    ring

theorem exceptional_zero (k : Fin 2) :
    exceptional s c A m k = 0 ↔ ∀ j < m+2, numerator s c A (m,j) k = 0 := by
  constructor
  · intro h j _
    rw [← exceptional_coeff,h,coeff_zero]
  intro h
  exact sum_eq_zero fun j hj => by rw [h j (mem_range.mp hj),map_zero]

variable {s c A m}

theorem Leading.some_exceptional (h : Leading m (numerator s c A)) :
    ∃ k, exceptional s c A m k ≠ 0 := by
  obtain ⟨j,hj⟩ := h.2
  by_contra! hzero
  apply hj
  funext k
  rw [← exceptional_coeff,hzero,coeff_zero]
  rfl

theorem Leading.new_center (h : Leading m (numerator s c A)) (d : ℝ) :
    Leading m (numerator s d A) := by
  have he (u v : ℝ) (l : ℕ) (k : Fin 2) :
      (exceptional s u A l k).eval (v-u) = numerator s v A (l,0) k := by
    rw [exceptional_eval,sub_add_cancel]
  have transfer (u v : ℝ) (l : ℕ) (hh : ∀ j, numerator s u A (l,j) = 0) :
      ∀ j, numerator s v A (l,j) = 0 := by
    intro j
    funext k
    have hu : exceptional s u A l k = 0 :=
      (exceptional_zero _ _ _ _ _).mpr (fun j _ => by rw [hh];rfl)
    have hv : exceptional s v A l k = 0 := by
      apply Polynomial.funext
      intro x
      rw [exceptional_eval,← he u (x+v),hu,eval_zero,eval_zero]
    rw [← exceptional_coeff,hv,coeff_zero]
    rfl
  refine ⟨fun i j hi => transfer c d i (fun l => h.1 i l hi) j,?_⟩
  obtain ⟨j,hj⟩ := h.2
  by_contra! hn
  exact hj (transfer d c m hn j)

end Plane.BlowupJet
