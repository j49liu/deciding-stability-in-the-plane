import Plane.ResolveTree
import Plane.ResolveProduct
import Plane.BlowupJetUniversal

/-! # Exact algebraic leading polynomials in the two real charts -/
noncomputable section
namespace Plane.Resolve
open Euler Euler.Net AlgebraicSeries BlowupJet Focal.Exact Finset

theorem slope_degree (A : Jet) (m : ℕ) (s : Bool) (k : Fin 2) :
    (slopePoly A m s k).natDegree ≤ m := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply (Polynomial.natDegree_C_mul_le ..).trans
  rw [Polynomial.natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

theorem slope_alg {A : Jet} {e : ℕ} (h : Coefficients machine e A)
    (m : ℕ) (s : Bool) (k : Fin 2) (i : ℕ) :
    IsAlgebraic ℚ ((slopePoly A m s k).coeff i) := by
  by_cases hi : i < m+1
  · simp [slopePoly,Polynomial.finsetSum_coeff,hi]
    let p := source s m i
    obtain ⟨y,hy⟩ := h.get p.1 p.2
    have he : vector y = A p := h.exactCoeff _ _ _ hy
    change IsAlgebraic ℚ (A p k)
    rw [← he]
    apply (algebraic_range _).mp
    fin_cases k
    · exact ⟨y.1,rfl⟩
    · exact ⟨y.2,rfl⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero.mp (slope_degree A m s k) i (by omega)]
    exact isAlgebraic_zero

theorem slope_read {A : Jet} {e m T : ℕ} (h : Coefficients machine e A)
    (ht : Isolates.Valid machine e m T) (s : Bool) (k : Fin 2) :
    slopePoly (read T) m s k = slopePoly A m s k := by
  apply sum_congr rfl
  intro i hi
  rw [read_eq h ht _ (source_degree _ (Nat.le_of_lt_succ (mem_range.mp hi))).le]

theorem slope_known {α : Type} [Primcodable α] {t m n : α → ℕ}
    (ht : Primrec t) (hm : Primrec m) (hn : Primrec n) (s : Bool) (k : Fin 2) :
    algebraicNames.Known (fun i => (slopePoly (read (t i)) (m i) s k).eval (n i)) := by
  simp only [slopePoly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]
  apply Known.sum (Primrec.succ.comp hm)
  have hd : Primrec (fun x : α × ℕ => m x.1 - x.2) := Primrec.nat_sub.comp (hm.comp .fst) .snd
  have hp : Primrec (fun x : α × ℕ => source s (m x.1) x.2) := by
    cases s
    · exact hd.pair .snd
    · exact Primrec.snd.pair hd
  exact (read_known (ht.comp .fst) hp k).mul ((Known.nat _ (hn.comp .fst)).pow .snd)

end Plane.Resolve
