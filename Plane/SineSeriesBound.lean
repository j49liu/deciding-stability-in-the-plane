import Plane.SineSeriesExact
import Plane.SineSeriesSin

/-! # A uniform absolute majorant for fixed sine expressions -/
noncomputable section
namespace Plane.SineSeries
open Euler.Net Jet
open AlgebraicSeries (Index)

private theorem exact_integer (z : ℤ) : Exact (fun _ : ℕ => ((z:ℝ):ℂ)) := by
  have he : ((z:ℝ):ℂ) = (z.toNat:ℂ) + -((-z).toNat:ℂ) := by
    push_cast
    have h := congrArg (fun i : ℤ => (i:ℂ)) (Int.toNat_sub_toNat_neg z)
    push_cast at h
    exact h.symm.trans (sub_eq_add_neg ..)
  rw [he]
  exact (Exact.nat (.const _)).add (Exact.nat (.const _)).neg

private theorem sinh_le (n : ℕ) : Real.sinh n ≤ ((4^n:ℕ):ℝ) := by
  have ht : Real.sinh n ≤ Real.exp n := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos n,Real.exp_pos (-(n:ℝ))]
  refine ht.trans ?_
  have he : Real.exp n = (Real.exp 1)^n := by rw [← Real.exp_nat_mul,mul_one]
  rw [he]
  push_cast
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

def BoundedSeries (f : ℕ → Pt → ℝ) :=
  ∃ (A : ℕ → Coeff) (B : ℕ × ℕ → ℕ), Rational A ∧ Primrec B ∧
    ∀ (e R : ℕ) (x : Pt), ‖x‖ ≤ (R:ℝ) → Fits x (A e) (f e x) (B (e,R))

theorem arithmetic {f : ℕ → Pt → ℝ} (h : Sine f) : BoundedSeries f := by
  induction h with
  | const z =>
    refine ⟨_,fun _ => z.natAbs,Rational.atom_of (exact_integer z) (0,0),.const _,?_⟩
    intro e R x _
    simpa using Fits.atom x (0,0) (z:ℝ)
  | param =>
    have he : Exact (fun e : ℕ => ((e:ℝ):ℂ)) := by
      simpa using Exact.nat (Primrec.id (α := ℕ))
    refine ⟨_,Prod.fst,Rational.atom_of he (0,0),.fst,?_⟩
    intro e R x _
    simpa using Fits.atom x (0,0) (e:ℝ)
  | coord i =>
    have he : Exact (fun _ : ℕ => ((1:ℝ):ℂ)) := by simpa using (Exact.one (α := ℕ))
    have hb (x : Pt) (i : Fin 2) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    fin_cases i
    · refine ⟨_,Prod.snd,Rational.atom_of he (1,0),.snd,?_⟩
      intro e R x hx
      simpa using (Fits.atom x (1,0) 1).mono (d := R) (by simpa using (hb x 0).trans hx)
    · refine ⟨_,Prod.snd,Rational.atom_of he (0,1),.snd,?_⟩
      intro e R x hx
      simpa using (Fits.atom x (0,1) 1).mono (d := R) (by simpa using (hb x 1).trans hx)
  | add _ _ h₁ h₂ =>
    obtain ⟨A,B,hA,hB,h⟩ := h₁
    obtain ⟨C,D,hC,hD,h'⟩ := h₂
    refine ⟨_,_,hA.plus hC,Primrec.nat_add.comp hB hD,?_⟩
    intro e R x hx
    rw [Nat.cast_add]
    exact (h e R x hx).plus (h' e R x hx)
  | mul _ _ h₁ h₂ =>
    obtain ⟨A,B,hA,hB,h⟩ := h₁
    obtain ⟨C,D,hC,hD,h'⟩ := h₂
    refine ⟨_,_,hA.product hC,Primrec.nat_mul.comp hB hD,?_⟩
    intro e R x hx
    rw [Nat.cast_mul]
    exact (h e R x hx).product_of (h' e R x hx)
  | sin _ hz ih =>
    obtain ⟨A,B,hA,hB,h⟩ := ih
    refine ⟨_,fun p => 4^B p,hA.sine_of,Series.pow_pr.comp (.const 4) hB,?_⟩
    intro e R x hx
    have he := (constant_of_zero (h e 0 0 (by simp))).trans hz
    exact ((h e R x hx).sine_of he).mono (sinh_le _)

end Plane.SineSeries
