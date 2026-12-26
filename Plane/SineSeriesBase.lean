import Plane.AlgebraicSeriesTerms
import Plane.SeriesOraclePrograms
import Plane.ScoreSyntax

/-! # Bivariate power series with an absolute bound

The bound concerns the sum of absolute values at one point. Multiplication
uses convolution on the rectangular set of possible input multi-indices.
-/
noncomputable section
namespace Plane.SineSeries
open Euler.Net Finset
open AlgebraicSeries (Index Row pair)

abbrev Coeff := Index → ℝ
def atom (p : Index) (c : ℝ) (q : Index) := if q = p then c else 0
def times (A B : Coeff) (p : Index) :=
  ∑ i ∈ range (p.1+1), ∑ j ∈ range (p.2+1), A (i,j) * B (p.1-i,p.2-j)
def power (A : Coeff) : ℕ → Coeff
  | 0 => atom (0,0) 1
  | n+1 => times (power A n) A
def sine (A : Coeff) (p : Index) :=
  ∑ n ∈ range (p.1+p.2+1), (-1:ℝ)^n * power A (2*n+1) p / ((2*n+1).factorial:ℝ)

def term (x : Pt) (A : Coeff) (p : Index) := x 0^p.1 * x 1^p.2 * A p

structure Fits (x : Pt) (A : Coeff) (y b : ℝ) : Prop where
  value : HasSum (term x A) y
  bound : (∑' p, |term x A p|) ≤ b

private abbrev Rect := (p : Index) × (Fin (p.1+1) × Fin (p.2+1))
private def rows : Rect ≃ Row × Row where
  toFun q := (⟨q.1.1,q.2.1⟩,⟨q.1.2,q.2.2⟩)
  invFun q := ⟨(q.1.1,q.2.1),q.1.2,q.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
private def regroup : Rect ≃ Index × Index :=
  (rows.trans (Equiv.prodCongr pair pair)).trans (Equiv.prodProdProdComm ℕ ℕ ℕ ℕ)

variable {A B : Coeff} {x : Pt} {a b c d : ℝ}

private theorem product (ha : HasSum A a) (hb : HasSum B b) :
    HasSum (times A B) (a*b) := by
  have hh := ha.mul hb (summable_mul_of_summable_norm ha.summable.norm hb.summable.norm)
  apply (regroup.hasSum_iff.mpr hh).sigma
  rintro ⟨i,j⟩
  apply (hasSum_fintype _).trans_eq
  rw [Fintype.sum_prod_type]
  simp only [times,← Fin.sum_univ_eq_sum_range]
  rfl

private theorem weighted (x : Pt) (A B : Coeff) :
    term x (times A B) = times (term x A) (term x B) := by
  funext p
  simp only [times,term,mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hh : x 0^i * x 0^(p.1-i) = x 0^p.1 := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  have hk : x 1^j * x 1^(p.2-j) = x 1^p.2 := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [← hh,← hk]
  ring

private theorem abs_times (A B : Coeff) (p : Index) :
    |times A B p| ≤ times (fun q => |A q|) (fun q => |B q|) p := by
  unfold times
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  simpa only [abs_mul] using abs_sum_le_sum_abs
    (fun j => A (i,j) * B (p.1-i,p.2-j)) (range (p.2+1))

theorem Fits.nonneg (h : Fits x A a b) : 0 ≤ b :=
  (tsum_nonneg fun _ => abs_nonneg _).trans h.bound

theorem Fits.mono (h : Fits x A a b) (h' : b ≤ d) : Fits x A a d :=
  ⟨h.value,h.bound.trans h'⟩

theorem Fits.plus (ha : Fits x A a b) (hc : Fits x B c d) :
    Fits x (A + B) (a+c) (b+d) := by
  have h : HasSum (term x (A+B)) (a+c) :=
    (ha.value.add hc.value).congr_fun fun p => by simp [term,mul_add]
  have ht := ha.value.summable.abs.hasSum.add hc.value.summable.abs.hasSum
  refine ⟨h,(h.summable.abs.tsum_le_tsum ?_ ht.summable).trans
    (ht.tsum_eq.le.trans (add_le_add ha.bound hc.bound))⟩
  intro p
  simpa only [term,Pi.add_apply,mul_add] using abs_add_le (term x A p) (term x B p)

theorem Fits.product_of (ha : Fits x A a b) (hc : Fits x B c d) :
    Fits x (times A B) (a*c) (b*d) := by
  have h : HasSum (term x (times A B)) (a*c) := by
    rw [weighted]
    exact product ha.value hc.value
  have ht := product ha.value.summable.abs.hasSum hc.value.summable.abs.hasSum
  refine ⟨h,(h.summable.abs.tsum_le_tsum ?_ ht.summable).trans
    (ht.tsum_eq.le.trans (mul_le_mul ha.bound hc.bound (tsum_nonneg fun _ => abs_nonneg _) ha.nonneg))⟩
  intro p
  rw [weighted]
  exact abs_times _ _ _

theorem Fits.atom (x : Pt) (p : Index) (a : ℝ) :
    Fits x (atom p a) (x 0^p.1 * x 1^p.2 * a) |x 0^p.1 * x 1^p.2 * a| := by
  constructor
  · apply (hasSum_ite_eq p _).congr_fun
    intro q
    by_cases h : q = p <;> simp [term,SineSeries.atom,h]
  apply le_of_eq
  apply HasSum.tsum_eq
  apply (hasSum_ite_eq p _).congr_fun
  intro q
  by_cases h : q = p <;> simp [term,SineSeries.atom,h]

theorem Fits.pow (ha : Fits x A a b) (n : ℕ) : Fits x (power A n) (a^n) (b^n) := by
  induction n with
  | zero => simpa [power] using Fits.atom x (0,0) 1
  | succ n ih =>
    rw [power,pow_succ,pow_succ]
    exact ih.product_of ha

end Plane.SineSeries
