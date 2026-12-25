import Plane.Binomial
import Plane.TaylorTail

/-! # Sparse Taylor inputs as planar coefficient queries -/
noncomputable section
namespace Plane.Taylor
open Scalar Machine Interpolation Jet Return.Tail

theorem series_diff (e : ℕ) : Differentiable ℂ (series (K := ℂ) e) := by
  by_cases h : Predicate e
  · obtain ⟨k,hk⟩ := (halts_iff_first e).mp h
    rw [show series (K := ℂ) e = _ from funext (on_first hk)]
    fun_prop
  · rw [show series (K := ℂ) e = _ from funext (on_diverge h)]
    fun_prop

theorem series_coeff (e n : ℕ) : coeff (series e) n =
    if n = 0 then 0 else (code e (n-1) : ℂ)⁻¹ := by
  by_cases h : Predicate e
  · obtain ⟨k,hk⟩ := (halts_iff_first e).mp h
    have he : series (K := ℂ) e = fun z => ((k+1).factorial : ℂ)⁻¹ * z^(k+1) := by
      funext z; rw [on_first hk,div_eq_mul_inv,mul_comm]
    rw [he,coeff,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
    by_cases hn : n = k+1
    · subst n
      have hne : ((k+1).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      simp [code,hk,hne]
    · rw [ite_eq_right hn,Nat.cast_zero,mul_zero,mul_zero]
      split
      · rfl
      · have hh : ¬ First e (n-1) := fun h' => by
          have := first_unique h' hk
          omega
        simp [code,hh]
  · have hn : ¬ First e (n-1) := fun h' => h ((halts_iff_first _).mpr ⟨_,h'⟩)
    rw [show series (K := ℂ) e = _ from funext (on_diverge h)]
    simp [coeff,code,hn]

theorem series_bound {R : ℕ} {z : ℂ} (e : ℕ) (hz : ‖z‖ ≤ R) :
    ‖series e z‖ ≤ Real.exp R := by
  by_cases h : Predicate e
  · obtain ⟨k,hk⟩ := (halts_iff_first e).mp h
    rw [on_first hk,norm_div,norm_pow,Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _)
      (by positivity)).trans (Real.pow_div_factorial_le_exp _ (by positivity) _)
  · rw [on_diverge h,norm_zero]
    exact (Real.exp_pos _).le

theorem local_program : TaylorData (series (K := ℂ)) := by
  refine ⟨series_diff,?_,fun p => Return.Tail.cutoff (2*(2*(p.2.1+1))) p.2.2,?_,?_⟩
  · simp only [series_coeff]
    exact Exact.branch (Primrec.eq.comp .snd (.const 0)) Exact.zero
      (Exact.nat (code_pr.comp .fst (Primrec.nat_sub.comp .snd (.const 1)))).inv
  · exact Return.Tail.cutoff_pr.comp (Primrec.nat_mul.comp (.const _)
      (Primrec.nat_mul.comp (.const _) (Primrec.succ.comp (Primrec.fst.comp .snd))))
      (Primrec.snd.comp .snd)
  · intro e n p N hn
    exact Majorant.tail_of_exp (series_diff e) (fun _ h => series_bound e h) hn

end Plane.Taylor

namespace Plane.Radial
open Complex

theorem linear {A : ℝ → ℝ} (h : ContDiff ℝ 1 A) :
    HasFDerivAt (field A) (((A 0:ℂ) + I) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hl := ((ofRealCLM.contDiff.comp (h.comp
    (contDiff_norm_sq ℝ (E := ℂ)))).add (contDiff_const (c := I))).differentiable
      one_ne_zero (0:ℂ)
  convert! hl.hasFDerivAt.mul (hasFDerivAt_id (𝕜 := ℝ) (0:ℂ)) using 1
  ext z; simp

end Plane.Radial
