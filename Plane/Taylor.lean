import Plane.Signs
import Plane.Index

/-! # Local lower bounds with a fixed linear center
At degree 2n+3 the perturbation, if present, is the homogeneous
polynomial (x²+y²)^(n+1) (x,y) divided by a positive natural.
A denominator code of zero means that the block vanishes.
-/
namespace Plane.Taylor
open Scalar Machine Plane.ODE Plane.Radial Plane.Index
local instance decFirst (e n : ℕ) : Decidable (First e n) := by
  unfold First
  infer_instance

def code (e n : ℕ) : ℕ := if First e n then (n+1).factorial else 0

-- Factorial recursion as in Scalar.AnalyticOrder.
theorem factorial_pr : Primrec Nat.factorial := by
  have h : Primrec₂ (fun (_ : ℕ) (k : ℕ) ↦ k.factorial) := by
    apply (Primrec.nat_rec (f := fun _ : ℕ ↦ (1 : ℕ)) (.const _)
      (g := fun _ p ↦ (p.1 + 1) * p.2)
      ((Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp .snd))
        (Primrec.snd.comp .snd)).to₂)).of_eq
    intro _ k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun t ↦ (k+1) * t) ih
  exact h.comp (.const 0) .id

theorem code_pr : Primrec₂ code :=
  Primrec.ite first_primrec (factorial_pr.comp (Primrec.succ.comp .snd)) (.const 0)

noncomputable section

def series {K : Type} [NormedField K] (e : ℕ) (s : K) :=
  ∑' n, s^(n+1) / (code e n : K)

theorem on_first {K : Type} [NormedField K] {e k : ℕ} (h : First e k) (s : K) :
    series e s = s^(k+1) / ((k+1).factorial : K) := by
  unfold series
  rw [tsum_eq_single k]
  · simp [code,h]
  · intro n hn
    simp [code,show ¬ First e n from fun h' => hn (first_unique h' h)]

theorem on_diverge {K : Type} [NormedField K] {e : ℕ} (h : ¬ Predicate e) (s : K) :
    series e s = 0 := by
  have hn : ∀ n, ¬ First e n := fun n h' => h ((halts_iff_first e).mpr ⟨n,h'⟩)
  simp [series,code,hn]

theorem polynomial (e : ℕ) :
    ∃ P : Polynomial ℚ, P.coeff 0 = 0 ∧
      (∀ s : ℂ, series e s = P.eval₂ (algebraMap ℚ ℂ) s) ∧
      (∀ s : ℝ, series e s = P.eval₂ (algebraMap ℚ ℝ) s) := by
  by_cases h : Predicate e
  · obtain ⟨k,hk⟩ := (halts_iff_first e).mp h
    refine ⟨Polynomial.X^(k+1) * Polynomial.C ((↑(k+1).factorial : ℚ)⁻¹),?_,?_,?_⟩
    · simp [Polynomial.coeff_X_pow]
    all_goals intro s; simp [on_first hk,Polynomial.eval₂_mul,div_eq_mul_inv]; exact mul_comm _ _
  · exact ⟨0,by simp,fun s => by simp [on_diverge h],fun s => by simp [on_diverge h]⟩

theorem regularity (e : ℕ) : ContDiff ℝ 1 (series (K := ℝ) e) := by
  by_cases h : Predicate e
  · obtain ⟨k,hk⟩ := (halts_iff_first e).mp h
    rw [show series (K := ℝ) e = _ from funext (on_first hk)]
    exact (contDiff_id.pow _).div_const _
  · rw [show series (K := ℝ) e = _ from funext (on_diverge h)]
    exact contDiff_const

theorem sign (e : ℕ) {s : ℝ} (hs : 0 < s) : 0 < series e s ↔ Predicate e := by
  constructor
  · intro hp
    by_contra hn
    rw [on_diverge hn] at hp
    exact lt_irrefl _ hp
  · intro h
    obtain ⟨k,hk⟩ := (halts_iff_first e).mp h
    rw [on_first hk]
    positivity

theorem ls_iff (e : ℕ) : LS (field (series e)) ↔ ¬ Predicate e := by
  rw [stable (regularity e)]
  constructor
  · intro h hp
    obtain ⟨s,hs,_,hn⟩ := h 1 zero_lt_one
    exact (not_lt.mpr hn) ((sign e hs).mpr hp)
  · intro hn ε hε
    exact ⟨ε/2,by linarith,by linarith,(on_diverge hn _).le⟩

theorem las_iff (e : ℕ) : LAS (field (-series e)) ↔ Predicate e := by
  rw [local_attract (A := -series e) (regularity e).neg]
  constructor
  · rintro ⟨r,hr,h⟩
    have hs : 0 < r/2 := by linarith
    exact (sign e hs).mp (neg_neg_iff_pos.mp (h _ hs (by linarith)))
  · exact fun h => ⟨1,zero_lt_one,fun _ hs _ => neg_neg_of_pos ((sign e hs).mpr h)⟩

theorem las_complete : Complete REPred (fun e => LAS (field (-series e))) := by
  simp only [las_iff]
  exact ⟨predicate_re,fun _ hp => re_manyOneReducible_predicate hp⟩

theorem ls_complete : Complete (fun P => REPred fun e => ¬ P e)
    (fun e => LS (field (series e))) := by
  simp only [ls_iff]
  refine ⟨?_,fun p hp => ?_⟩
  · change REPred (fun e => ¬¬ Predicate e)
    simpa using predicate_re
  obtain ⟨f,hf,he⟩ := re_manyOneReducible_predicate hp
  exact ⟨f,hf,fun e => by simpa using not_congr (he e)⟩

theorem ls_undecidable : ¬ ComputablePred (fun e => LS (field (series e))) := by
  intro h
  apply predicate_not_computable
  simpa only [ls_iff,not_not] using h.not

theorem las_undecidable : ¬ ComputablePred (fun e => LAS (field (-series e))) := by
  simp only [las_iff]
  exact predicate_not_computable

end
end Plane.Taylor
