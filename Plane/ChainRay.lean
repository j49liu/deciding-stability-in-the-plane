import Plane.Chain

/-! # Recovering a bivariate Taylor row from derivatives along lines -/

noncomputable section
namespace Plane.Chain
open Euler.Net AlgebraicSeries Filter Topology Finset

def ray (s : ℕ) (t : ℝ) : Pt := ![t,t*(s:ℝ)]

variable {F : Pt → Pt} {A : Resolve.Jet}

theorem ray_series (h : Resolve.Expansion A F) (s : ℕ) (k : Fin 2) :
    HasFPowerSeriesAt (fun t => F (ray s t) k)
      (FormalMultilinearSeries.ofScalars ℝ
        (fun n => ∑ j ∈ range (n+1), (s:ℝ)^j * A (n-j,j) k)) 0 := by
  have ht : Tendsto (ray s) (𝓝 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact tendsto_id
    · simpa [ray] using
        (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).mul_const (s:ℝ)
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [ht.eventually h] with t ht
  rw [zero_add]
  have hs := (proj k).hasSum ht
  apply ((pair.trans (Equiv.prodComm ℕ ℕ)).hasSum_iff.mpr hs).sigma
  intro n
  rw [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,mul_comm,sum_mul,
    ← Fin.sum_univ_eq_sum_range (fun j => (s:ℝ)^j * A (n-j,j) k * t^n)]
  apply (hasSum_fintype _).congr_fun
  intro i
  change term A (ray s t) (n-i.val,i.val) k = _
  simp only [term,ray,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.smul_apply,smul_eq_mul]
  rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
  ring

theorem ray_deriv (h : Resolve.Expansion A F) (s : ℕ) (k : Fin 2) (n : ℕ) :
    iteratedDeriv n (fun t => F (ray s t) k) 0 =
      (n.factorial : ℝ) * ∑ j ∈ range (n+1), (s:ℝ)^j * A (n-j,j) k := by
  obtain ⟨r,hr⟩ := ray_series h s k
  rw [iteratedDeriv_eq_iteratedFDeriv,← hr.factorial_smul 1 n,nsmul_eq_mul]
  simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff]

open Polynomial in
theorem interpolate (n : ℕ) (u : ℕ → ℝ)
    (h : ∀ s : ℕ, IsAlgebraic ℚ (∑ j ∈ range (n+1), (s:ℝ)^j * u j)) :
    ∀ j ≤ n, IsAlgebraic ℚ (u j) := by
  let p : Polynomial ℝ := ∑ j ∈ range (n+1), C (u j) * X^j
  have he : ∀ s : ℕ, 0 ≤ s → IsAlgebraic ℚ (p.eval (s:ℝ)) := by
    intro s _
    have hp : p.eval (s:ℝ) = ∑ j ∈ range (n+1), (s:ℝ)^j * u j := by
      simp only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
      exact sum_congr rfl (fun j _ => mul_comm _ _)
    rw [hp]
    exact h s
  intro j hj
  have ha := Isolates.Level.Project.coeff_algebraic (p := p) le_rfl he j
  simpa [p,finsetSum_coeff,coeff_C_mul_X_pow,Nat.lt_succ_iff,hj] using ha

end Plane.Chain
