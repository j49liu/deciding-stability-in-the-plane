import Plane.TaylorAlgBasic

/-!
# The bivariate Cauchy product

The input series sum unconditionally in a finite-dimensional space.
Absolute convergence permits grouping the product by the two output
exponents, with a finite rectangle of summands for each coefficient.
-/
noncomputable section
namespace Plane.Foliate.TaylorAlg
open Euler.Net Filter Topology Finset
open AlgebraicSeries (Index Row pair term proj)
open Resolve (Jet)

def binary (b : Bool) (A B : Jet) (p : Index) :=
  if b then
    ∑ i ∈ range (p.1+1), ∑ j ∈ range (p.2+1), A (i,j) 0 * B (p.1-i,p.2-j) 0
  else A p 0 + B p 0

private abbrev Rect := (p : Index) × (Fin (p.1+1) × Fin (p.2+1))

private def rows : Rect ≃ Row × Row where
  toFun q := (⟨q.1.1,q.2.1⟩,⟨q.1.2,q.2.2⟩)
  invFun q := ⟨(q.1.1,q.2.1),q.1.2,q.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def regroup : Rect ≃ Index × Index :=
  (rows.trans (Equiv.prodCongr pair pair)).trans (Equiv.prodProdProdComm ℕ ℕ ℕ ℕ)

private theorem finite_sum {α : Type} [Fintype α] {f : α → ℝ} {s : ℝ}
    (h : ∑ i, f i = s) : HasSum f s := h ▸ hasSum_fintype f

variable {A B : Jet} {z a c : Pt}

theorem add_sum (ha : HasSum (term A z) a) (hc : HasSum (term B z) c) :
    HasSum (fun p : Index => z 0^p.1 * z 1^p.2 * binary false A B p) (a 0 + c 0) := by
  apply (((proj 0).hasSum ha).add ((proj 0).hasSum hc)).congr_fun
  intro p
  simp [binary,term,proj,mul_add]

theorem mul_sum (ha : HasSum (term A z) a) (hc : HasSum (term B z) c) :
    HasSum (fun p : Index => z 0^p.1 * z 1^p.2 * binary true A B p) (a 0 * c 0) := by
  have hu := (proj 0).hasSum ha
  have hv := (proj 0).hasSum hc
  have hh := hu.mul hv (summable_mul_of_summable_norm hu.summable.norm hv.summable.norm)
  apply (regroup.hasSum_iff.mpr hh).sigma
  rintro ⟨i,j⟩
  apply finite_sum
  rw [Fintype.sum_prod_type]
  simp only [binary,ite_true,Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro l _
  change term A z (k.val,l.val) 0 * term B z (i-k.val,j-l.val) 0 = _
  have hi : z 0^k.val * z 0^(i-k.val) = z 0^i := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)]
  have hj : z 1^l.val * z 1^(j-l.val) = z 1^j := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ l.isLt)]
  simp only [term,Pi.smul_apply,smul_eq_mul]
  rw [← hi,← hj]
  ring

end Plane.Foliate.TaylorAlg
