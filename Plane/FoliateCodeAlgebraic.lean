import Plane.FoliateCode
import Plane.BlowupJetTable

/-!
# Algebraicity of the implicit jet

At degree n the single unknown coefficient q[n] occurs linearly, with
multiplier equal to the nonzero vertical partial derivative. Every
other term uses only the previously determined coefficients.
-/
noncomputable section
namespace Plane.Foliate
open Finset Polynomial AlgebraicSeries
open Resolve (Jet)
open Focal.Exact (algebraic_range algebraicNames)

theorem curve_sum (A : Jet) (s : ℝ) (q : ℝ[X]) (k : Fin 2) (n : ℕ) :
    curveCoeff A s q k n =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), s^i * A (i,j) k * (q^j).coeff (n-i) := by
  simp only [curveCoeff,curvePoly,finsetSum_coeff]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]

namespace Curve

variable {A : Jet} {q : ℝ[X]} {s t : ℝ} {i j k n : ℕ}

theorem coefficient_mul (p q : ℝ[X]) (n : ℕ) :
    (p*q).coeff n = ∑ i ∈ range (n+1), p.coeff i * q.coeff (n-i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) n

theorem algebraic_sum {α : Type} {I : Finset α} {f : α → ℝ}
    (h : ∀ i ∈ I, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty];exact isAlgebraic_zero
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun _ hj => h _ (mem_insert_of_mem hj)))

theorem alg_pow (ha : ∀ i ≤ k, IsAlgebraic ℚ (q.coeff i)) (j : ℕ) :
    IsAlgebraic ℚ ((q^j).coeff k) := by
  induction j generalizing k with
  | zero =>
    rw [pow_zero,coeff_one]
    split <;> first | exact isAlgebraic_one | exact isAlgebraic_zero
  | succ j ih =>
    rw [pow_succ,coefficient_mul]
    apply algebraic_sum
    intro i hi
    have hh := Nat.le_of_lt_succ (mem_range.mp hi)
    exact (ih (fun _ hj => ha _ (hj.trans hh))).mul (ha _ (Nat.sub_le k i))

private theorem alg_other (hz : q.coeff 0 = 0)
    (ha : ∀ i < n, IsAlgebraic ℚ (q.coeff i)) (hn : 0 < n)
    (hij : (i,j) ≠ ((0,1) : ℕ × ℕ)) :
    IsAlgebraic ℚ ((q^j).coeff (n-i)) := by
  by_cases hi : i = 0
  · subst i
    rw [Nat.sub_zero]
    cases j with
    | zero =>
      rw [pow_zero,coeff_one,ite_eq_right hn.ne']
      exact isAlgebraic_zero
    | succ j =>
      have hj : j ≠ 0 := by rintro rfl;exact hij rfl
      rw [pow_succ,coefficient_mul]
      apply algebraic_sum
      intro a ha'
      have hal := Nat.le_of_lt_succ (mem_range.mp ha')
      by_cases h0 : a = 0
      · have he : (q^j).coeff 0 = 0 := by
          rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hz,zero_pow hj]
        rw [h0,he,zero_mul]
        exact isAlgebraic_zero
      by_cases h1 : a = n
      · rw [h1,Nat.sub_self,hz,mul_zero]
        exact isAlgebraic_zero
      exact (alg_pow (fun _ hi => ha _ (hi.trans_lt (lt_of_le_of_ne hal h1))) j).mul
        (ha _ (by omega))
  · exact alg_pow (fun _ hh => ha _ (by omega)) j

theorem algebraic {g : Isolates.Graph} {e : ℕ} (he : Coefficients g e A)
    (p : Index) (k : Fin 2) : IsAlgebraic ℚ (A p k) := by
  obtain ⟨v,hv⟩ := he.get p.1 p.2
  rw [← he.exactCoeff _ _ _ hv]
  apply (algebraic_range _).mp
  fin_cases k
  · exact ⟨v.1,rfl⟩
  · exact ⟨v.2,rfl⟩

theorem forced {g : Isolates.Graph} {e : ℕ} (he : Coefficients g e A)
    (hn : A (0,1) 1 ≠ 0) (hs : IsAlgebraic ℚ s) (hz : q.coeff 0 = 0)
    (hv : ∀ i ≤ n, curveCoeff A s q 1 i = 0) :
    ∀ i ≤ n, IsAlgebraic ℚ (q.coeff i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h0 : i = 0
    · rw [h0,hz];exact isAlgebraic_zero
    let S := (range (i+1)) ×ˢ (range (i+1))
    let f (p : Index) := s^p.1 * A p 1 * (q^p.2).coeff (i-p.1)
    have hp : (0,1) ∈ S := by simp [S];omega
    let r := ∑ p ∈ S.erase (0,1), f p
    have ha : IsAlgebraic ℚ r := by
      apply algebraic_sum
      rintro ⟨a,b⟩ hab
      have hq := alg_other hz (fun j hj => ih j hj (by omega)) (Nat.pos_of_ne_zero h0)
        (mem_erase.mp hab).1
      exact ((hs.pow a).mul (algebraic he (a,b) 1)).mul hq
    have hr : r + A (0,1) 1 * q.coeff i = 0 := by
      have hh : f (0,1) = A (0,1) 1 * q.coeff i := by simp [f]
      unfold r
      rw [← hh,sum_erase_add S f hp,sum_product]
      simpa [f,curve_sum] using hv i hi
    rw [show q.coeff i = (-r) * (A (0,1) 1)⁻¹ by
      rw [← div_eq_mul_inv,eq_div_iff hn]
      linarith]
    exact ha.neg.mul (algebraic he (0,1) 1).inv

end Curve
end Plane.Foliate
