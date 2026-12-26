import Plane.Chain
import Plane.BlowupJetTable

/-! # Recovering a homogeneous block from derivatives in integer directions -/
noncomputable section
namespace Plane.Chain
open Polynomial Finset Euler.Net AlgebraicSeries
open Isolates (Coeff atIndex)
open Focal.Exact (algebraicNames algebraic_range)

def Valid (e n T : ℕ) (k : Fin 2) :=
  ∀ s < n+1, sample e s k n = (n.factorial : ℝ) *
    ∑ j ∈ range (n+1), (s:ℝ)^j * vector (atIndex T n j) k

def graph : Isolates.Graph := fun e i j a =>
  ∃ T, atIndex T (i+j) j = a ∧ Valid e (i+j) T 0 ∧ Valid e (i+j) T 1

def block (n : ℕ) (v : ℕ → ℝ) : ℝ[X] := ∑ j ∈ range (n+1), X^j * C (v j)

theorem degree_block (n : ℕ) (v : ℕ → ℝ) : (block n v).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact natDegree_mul_le.trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hj))

theorem coeff_block (v : ℕ → ℝ) {j n : ℕ} (hj : j ≤ n) : (block n v).coeff j = v j := by
  rw [block,finsetSum_coeff,sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · simp
  intro i _ hi
  simp [coeff_X_pow,Ne.symm hi]

theorem grid {n : ℕ} {u v : ℕ → ℝ}
    (h : ∀ s < n+1, ∑ j ∈ range (n+1), (s:ℝ)^j * u j =
      ∑ j ∈ range (n+1), (s:ℝ)^j * v j) {j : ℕ} (hj : j ≤ n) : u j = v j := by
  have he := BlowupRoots.grid (degree_block n u) (degree_block n v)
    (fun s hs => by simpa only [block,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C] using h s hs)
  exact (coeff_block u hj).symm.trans ((congrArg (fun p => coeff p j) he).trans (coeff_block v hj))


def Samples (e : ℕ) (A : Resolve.Jet) :=
  ∀ s k n, sample e s k n = (n.factorial : ℝ) *
    ∑ j ∈ range (n+1), (s:ℝ)^j * A (n-j,j) k

variable {e : ℕ} {A : Resolve.Jet}

theorem Samples.exact (h : Samples e A) {i j : ℕ} {a : Coeff} (ha : graph e i j a) :
    vector a = A (i,j) := by
  obtain ⟨T,rfl,h₀,h₁⟩ := ha
  funext k
  have hv : Valid e (i+j) T k := by fin_cases k <;> assumption
  have he := grid (n := i+j) (j := j) (u := fun l => vector (atIndex T (i+j) l) k)
    (v := fun l => A (i+j-l,l) k) (fun s hs => mul_left_cancel₀
      (by positivity : ((i+j).factorial:ℝ) ≠ 0) ((hv s hs).symm.trans (h s k _))) (by omega)
  simpa using he

theorem Samples.coefficients (h : Samples e A)
    (ha : ∀ i j k, IsAlgebraic ℚ (A (i,j) k)) : Coefficients graph e A := by
  refine ⟨?_,fun _ _ _ hg => h.exact hg⟩
  intro i j
  let n := i+j
  have names (l : ℕ) : ∃ a : Coeff, vector a = A (n-l,l) := by
    obtain ⟨x,hx⟩ := (algebraic_range _).mpr (ha (n-l) l 0)
    obtain ⟨y,hy⟩ := (algebraic_range _).mpr (ha (n-l) l 1)
    refine ⟨(x,y),funext fun k => ?_⟩
    fin_cases k
    · exact hx
    · exact hy
  choose v hv using names
  let t : List Coeff := List.ofFn fun a : Fin ((n+1)^2) => v a.val.unpair.2
  have ht (l : ℕ) (hl : l ≤ n) :
      vector (atIndex (Encodable.encode t) n l) = A (n-l,l) := by
    have hlt : Nat.pair n l < (n+1)^2 := by
      simpa [max_eq_left hl] using Nat.pair_lt_max_add_one_sq n l
    simpa only [atIndex,Isolates.row,t,Encodable.encodek,List.getD_eq_getElem?_getD,
      List.getElem?_ofFn,dite_eq_left hlt,Option.getD_some,Nat.unpair_pair] using hv l
  have hh (k : Fin 2) : Valid e n (Encodable.encode t) k := by
    intro s _
    rw [h]
    congr 1
    apply sum_congr rfl
    intro l hl
    rw [ht l (Nat.le_of_lt_succ (mem_range.mp hl))]
  exact ⟨_,_,rfl,hh 0,hh 1⟩

end Plane.Chain
