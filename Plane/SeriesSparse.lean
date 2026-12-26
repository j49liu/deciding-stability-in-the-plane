import Plane.SeriesOracleComplete
import Plane.ReflectGerm
import Plane.LocalProgram

/-! # Full Taylor indices for both sparse halting reductions -/
noncomputable section
namespace Plane.Euler.Net.Series
open Plane.Interpolation Scalar.Machine

theorem cart_pointField (a : ℝ → ℝ) : cart a = pointField (Radial.field a) := by
  funext x
  change cart a x = plane (Radial.field a (plane.symm x))
  rw [cart_plane,plane.apply_symm_apply]

private theorem sparse_real (e : ℕ) (s : ℝ) :
    ((Plane.Taylor.series e s : ℝ) : ℂ) = Plane.Taylor.series e (s : ℂ) := by
  simp [Plane.Taylor.series,Complex.ofReal_tsum]

private theorem sparse_zero (e : ℕ) : Plane.Taylor.series e (0 : ℝ) = 0 := by
  simp [Plane.Taylor.series]

private theorem sparse_negative :
    TaylorData (fun e => -Plane.Taylor.series (K := ℂ) e) := by
  refine ⟨fun e => (Plane.Taylor.series_diff e).neg,?_,
    fun p => Return.Tail.cutoff (2*(2*(p.2.1+1))) p.2.2,?_,?_⟩
  · simpa only [Return.Tail.coeff,iteratedDeriv_neg,mul_neg] using
      Plane.Taylor.local_program.exactCoeff.neg
  · exact Return.Tail.cutoff_pr.comp (Primrec.nat_mul.comp (.const _)
      (Primrec.nat_mul.comp (.const _) (Primrec.succ.comp (Primrec.fst.comp .snd))))
      (Primrec.snd.comp .snd)
  intro e n p N hn
  refine Majorant.tail_of_exp ((Plane.Taylor.series_diff e).neg) (fun z hz => ?_) hn
  rw [Pi.neg_apply,norm_neg]
  exact Plane.Taylor.series_bound e hz

theorem sparse_ls :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      Accepts (g e) (pointField (Radial.field (Plane.Taylor.series e))) ∧
      Focal.Input.Linear (Radial.field (Plane.Taylor.series e)) ∧
      (ODE.LS (Radial.field (Plane.Taylor.series e)) ↔ ¬ Predicate e) := by
  obtain ⟨g,hg,h⟩ := cart_program (a := Plane.Taylor.series (K := ℝ))
    Plane.Taylor.local_program sparse_real
  refine ⟨g,hg,fun e => ⟨by rw [← cart_pointField]; exact h e,?_,Plane.Taylor.ls_iff e⟩⟩
  simpa [Focal.Input.Linear,sparse_zero] using Radial.linear (Plane.Taylor.regularity e)

theorem sparse_las :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      Accepts (g e) (pointField (Radial.field (-Plane.Taylor.series e))) ∧
      Focal.Input.Linear (Radial.field (-Plane.Taylor.series e)) ∧
      (ODE.LAS (Radial.field (-Plane.Taylor.series e)) ↔ Predicate e) := by
  obtain ⟨g,hg,h⟩ := cart_program (a := fun e => -Plane.Taylor.series (K := ℝ) e)
    sparse_negative (by intro e s; simp [sparse_real])
  refine ⟨g,hg,fun e => ⟨by rw [← cart_pointField]; exact h e,?_,Plane.Taylor.las_iff e⟩⟩
  simpa [Focal.Input.Linear,sparse_zero] using! Radial.linear (Plane.Taylor.regularity e).neg

end Plane.Euler.Net.Series
