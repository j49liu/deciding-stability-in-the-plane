import Plane.SineSeriesBase

/-! # Substituting into the sine series

Vanishing constant term makes each output coefficient a finite sum.
The absolute double sum is majorized by the hyperbolic sine series.
-/
noncomputable section
namespace Plane.SineSeries
open Euler.Net Finset
open AlgebraicSeries (Index)

variable {A : Coeff} {x : Pt} {a b : ℝ}

theorem constant_of_zero (h : Fits 0 A a b) : A (0,0) = a := by
  apply HasSum.unique _ h.value
  apply (hasSum_ite_eq (0,0) _).congr_fun
  rintro ⟨i,j⟩
  cases i <;> cases j <;> simp [term]

theorem power_low (hz : A (0,0) = 0) (n : ℕ) (p : Index) (hp : p.1 + p.2 < n) :
    power A n p = 0 := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rw [power,times]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    rw [mem_range] at hi hj
    by_cases hl : i+j < n
    · rw [ih (i,j) hl,zero_mul]
    rw [show p.1-i = 0 by omega,show p.2-j = 0 by omega,hz,mul_zero]

private def piece (x : Pt) (A : Coeff) (r : ℕ × Index) :=
  (-1:ℝ)^r.1 * term x (power A (2*r.1+1)) r.2 / ((2*r.1+1).factorial:ℝ)

private theorem piece_sum (h : Fits x A a b) (n : ℕ) :
    HasSum (fun p => piece x A (n,p)) ((-1:ℝ)^n * a^(2*n+1) / ((2*n+1).factorial:ℝ)) := by
  exact ((h.pow _).value.mul_left _).div_const _

private theorem piece_bound (h : Fits x A a b) (n : ℕ) :
    (∑' p, |piece x A (n,p)|) ≤ b^(2*n+1) / ((2*n+1).factorial:ℝ) := by
  simp only [piece,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
  rw [tsum_div_const]
  exact div_le_div_of_nonneg_right (h.pow _).bound (by positivity)

private theorem abs_summable (h : Fits x A a b) :
    Summable (fun r => |piece x A r|) ∧ (∑' r, |piece x A r|) ≤ Real.sinh b := by
  have hf := Real.hasSum_sinh b
  have hg := Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun _ => abs_nonneg _))
    (piece_bound h) hf.summable
  have hs : Summable (fun r => |piece x A r|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun n => (piece_sum h n).summable.abs,hg⟩
  exact ⟨hs,hs.tsum_prod.le.trans
    ((hg.tsum_le_tsum (piece_bound h) hf.summable).trans_eq hf.tsum_eq)⟩

private theorem collect (x : Pt) (hz : A (0,0) = 0) (p : Index) :
    HasSum (fun n => piece x A (n,p)) (term x (sine A) p) := by
  have he : term x (sine A) p = ∑ n ∈ range (p.1+p.2+1), piece x A (n,p) := by
    simp only [term,sine,mul_sum,piece]
    apply sum_congr rfl
    intro n _
    ring
  rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [mem_range] at hn
  simp [piece,term,power_low hz (2*n+1) p (by omega)]

theorem Fits.sine_of (h : Fits x A a b) (hz : A (0,0) = 0) :
    Fits x (sine A) (Real.sin a) (Real.sinh b) := by
  obtain ⟨ha,hb⟩ := abs_summable h
  have hs : Summable (piece x A) := Summable.of_norm_bounded ha (by simp)
  have hy : HasSum (piece x A) (Real.sin a) :=
    hs.hasSum_iff.mpr ((hs.hasSum.prod_fiberwise (piece_sum h)).unique (Real.hasSum_sin a))
  have ht := (Equiv.prodComm Index ℕ).hasSum_iff.mpr hy
  have hv : HasSum (term x (sine A)) (Real.sin a) := ht.prod_fiberwise (collect x hz)
  have hw := (Equiv.prodComm Index ℕ).hasSum_iff.mpr ha.hasSum
  have hu : HasSum (fun p => ∑' n, |piece x A (n,p)|) (∑' r, |piece x A r|) :=
    hw.prod_fiberwise fun p => (hw.summable.prod_factor p).hasSum
  refine ⟨hv,(hv.summable.abs.tsum_le_tsum ?_ hu.summable).trans (hu.tsum_eq.le.trans hb)⟩
  intro p
  rw [← (collect x hz p).tsum_eq]
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (collect x hz p).summable.norm

end Plane.SineSeries
