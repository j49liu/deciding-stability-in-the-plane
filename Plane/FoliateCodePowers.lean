import Plane.FoliateCodeAlgebraic

/-!
# Finite multiplication tables for a polynomial certificate

Row j stores the coefficients through order n of q^j. Row zero
represents 1 and row one supplies the polynomial itself. The other
rows are checked by finite convolution.
-/
noncomputable section
namespace Plane.Foliate.Curve
open Finset Polynomial AlgebraicSeries
open Resolve (Jet)
open Focal.Exact (algebraic_range algebraicNames)
open Isolates (atIndex Coeff)

def entry (u j k : ℕ) := algebraicNames.val (atIndex u j k).1

def Powers (u n : ℕ) :=
  (∀ k < n+1, entry u 0 k = if k = 0 then 1 else 0) ∧
  ∀ j < n+1, ∀ k < n+1,
    entry u (j+1) k = ∑ i ∈ range (k+1), entry u j i * entry u 1 (k-i)

def polynomial (u n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (n+1), C (entry u 1 i) * X^i

def Matches (u n : ℕ) (q : ℝ[X]) :=
  ∀ j ≤ n+1, ∀ k ≤ n, entry u j k = (q^j).coeff k

variable {u n : ℕ} {q : ℝ[X]}

theorem polynomial_coeff {k : ℕ} (hk : k ≤ n) :
    (polynomial u n).coeff k = entry u 1 k := by
  simp [polynomial,finsetSum_coeff,show k < n+1 by omega]

theorem Powers.matches (h : Powers u n) : Matches u n (polynomial u n) := by
  intro j
  induction j with
  | zero =>
    intro _ k hk
    rw [pow_zero,coeff_one,h.1 k (by omega)]
  | succ j ih =>
    intro hj k hk
    rw [pow_succ,coefficient_mul,h.2 j (by omega) k (by omega)]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [ih (by omega) i (by omega),polynomial_coeff (by omega)]

theorem Matches.powers (h : Matches u n q) : Powers u n := by
  constructor
  · intro k hk
    rw [h _ (by omega) _ (by omega),pow_zero,coeff_one]
  · intro j hj k hk
    rw [h _ (by omega) _ (by omega),pow_succ,coefficient_mul]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [h j (by omega) i (by omega),h 1 (by omega) (k-i) (by omega),pow_one]

theorem Matches.zero (h : Matches u n q) : entry u 1 0 = q.coeff 0 := by
  rw [h _ (by omega) _ (by omega),pow_one]

theorem matches_exists (ha : ∀ i ≤ n, IsAlgebraic ℚ (q.coeff i)) :
    ∃ u, Matches u n q := by
  have hx (j k : ℕ) : ∃ a, k ≤ n → algebraicNames.val a = (q^j).coeff k := by
    by_cases hk : k ≤ n
    · obtain ⟨a,he⟩ := (algebraic_range _).mpr
        (alg_pow (fun i hi => ha i (hi.trans hk)) j)
      exact ⟨a,fun _ => he⟩
    exact ⟨0,fun h => (hk h).elim⟩
  choose a he using hx
  let l : List Coeff := List.ofFn fun p : Fin ((n+2)^2) =>
    (a p.val.unpair.1 p.val.unpair.2,0)
  refine ⟨Encodable.encode l,fun j hj k hk => ?_⟩
  have hl : Nat.pair j k < (n+2)^2 := (Nat.pair_lt_max_add_one_sq j k).trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le hj (by omega))) 2)
  simp only [entry,atIndex,Isolates.row,Encodable.encodek,l,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dite_eq_left hl,Option.getD_some,Nat.unpair_pair]
  exact he _ _ hk

theorem polynomial_algebraic (u n i : ℕ) : IsAlgebraic ℚ ((polynomial u n).coeff i) := by
  by_cases hi : i ≤ n
  · rw [polynomial_coeff hi]
    exact (algebraic_range _).mp ⟨_,rfl⟩
  have hh : ¬ i < n+1 := by omega
  simp [polynomial,finsetSum_coeff,hh,isAlgebraic_zero]

def value (A : Jet) (s : ℝ) (u : ℕ) (k : Fin 2) (i : ℕ) :=
  ∑ l ∈ range (i+1), ∑ j ∈ range (i+1), s^l * A (l,j) k * entry u j (i-l)

def Result (A : Jet) (s t : ℝ) (u n : ℕ) :=
  entry u 1 0 = 0 ∧ (∀ i < n+1, value A s u 1 i = 0) ∧
    (∀ i < n, value A s u 0 i = 0) ∧ 0 < t * value A s u 0 n

variable {A : Jet} {s t : ℝ}

theorem Matches.value (h : Matches u n q) (A : Jet) (s : ℝ) (k : Fin 2) {i : ℕ} (hi : i ≤ n) :
    value A s u k i = curveCoeff A s q k i := by
  rw [Curve.value,curve_sum]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [h _ (by omega) _ (by omega)]

theorem Matches.result (h : Matches u n q) (A : Jet) (s t : ℝ) :
    Result A s t u n ↔ CurveTest A s t n q := by
  rw [Result,CurveTest,h.zero,h.value A s 0 le_rfl]
  simp only [Nat.lt_succ_iff]
  refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact forall_congr' fun i => forall_congr' fun hi => by rw [h.value A s 1 hi]
  · exact forall_congr' fun i => forall_congr' fun hi => by rw [h.value A s 0 hi.le]

theorem replace {g : Isolates.Graph} {e : ℕ} (he : Coefficients g e A)
    (hn : A (0,1) 1 ≠ 0) (hs : IsAlgebraic ℚ s) (hq : CurveTest A s t n q) :
    ∃ p : ℝ[X], CurveTest A s t n p ∧ ∀ i, IsAlgebraic ℚ (p.coeff i) := by
  obtain ⟨u,hu⟩ := matches_exists (forced he hn hs hq.1 hq.2.1)
  exact ⟨_,(hu.powers.matches.result A s t).mp ((hu.result A s t).mpr hq),polynomial_algebraic _ _⟩

end Plane.Foliate.Curve
