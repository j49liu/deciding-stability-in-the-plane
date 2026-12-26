import Plane.ReflectSeries

/-! # Correctness of the homogeneous coefficient lists -/
noncomputable section
namespace Plane.Focal.Input
open Euler.Net AlgebraicSeries
open Escape (coords)
open Exact (algebraicNames)
open Finset

private theorem row_sum (n : ℕ) (g : ℕ → ℕ × ℕ) (d : ℕ) (z : ℂ) :
    algebraicNames.row d ((List.range n).map g) () z =
      ∑ k ∈ range n, algebraicNames.term d (g k) () z := by
  induction n with
  | zero => simp [Exact.row]
  | succ n ih =>
    rw [sum_range_succ,← ih,List.range_succ]
    simp [Exact.row]

private theorem coordinate (b : Bool) (a : Isolates.Coeff) :
    algebraicNames.val (column b a) = vector a (if b then 1 else 0) := by
  cases b <;> rfl

variable {A : AlgebraicSeries.Index → Pt} {g : Isolates.Graph} {e : ℕ}

theorem eval_row (hc : Coefficients g e A) (d : ℕ) (v : Values)
    (hv : ∀ k < d+1, g e k (d-k) (v.getD k (0,0))) (b : Bool) (z : ℂ) :
    algebraicNames.row d ((List.range (d+1)).map (entry d v b)) () z =
      series A d (fun _ => coords z) (if b then 1 else 0) := by
  rw [row_sum,AlgebraicSeries.diagonal,Finset.sum_apply]
  have he : (∑ k : Fin (d+1), term A (coords z) (pair ⟨d,k⟩) (if b then 1 else 0)) =
      ∑ k ∈ range (d+1), term A (coords z) (k,d-k) (if b then 1 else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => term A (coords z) (k,d-k) (if b then 1 else 0)) _
  rw [he]
  apply sum_congr rfl
  intro k hk
  have hn := mem_range.mp hk
  have h₁ : d-(d-k) = k := by omega
  have h₂ : min (d-k) d = d-k := by omega
  simp only [Exact.term,entry,scale,mon,h₁,h₂,coordinate,hc.exactCoeff _ _ _ (hv k hn),
    term,Pi.smul_apply,smul_eq_mul,coord_re,coord_im,mul_comm]

theorem accurate (hg : Isolates.Enumerable g) (hc : Coefficients g e A) :
    algebraicNames.Accurate (oracle hg) e (diagonal (fun _ => expansion A)) := by
  constructor
  · intro i
    choose f hf using fun k => hc.get k (i+1-k)
    let v := List.ofFn (fun j : Fin (i+1+1) => f j)
    refine ⟨_,v,rfl,fun k hk => ?_⟩
    rw [Exact.table_get f _ hk]
    exact hf k
  · rintro i q ⟨v,rfl,hv⟩
    constructor
    · funext a z
      exact (eval_row hc (i+1) v hv false z).symm
    · funext a z
      exact (eval_row hc (i+1) v hv true z).symm

end Plane.Focal.Input
