import Plane.LocalProgram

/-! # Isolation in polynomial fields supplied by Taylor programs

The first coordinate is x. The second coordinate is y times a Taylor
program evaluated at x²+y². On the y-axis the only potential nonzero
term is a positive multiple of an odd power of y.
-/
noncomputable section
namespace Plane.Taylor
open Scalar Machine Index

def axis (e : ℕ) (z : ℂ) : ℂ := ⟨z.re,series e (‖z‖^2) * z.im⟩

def Isolated (F : ℂ → ℂ) := F 0 = 0 ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ → F z = 0 → z = 0

theorem axis_iff (e : ℕ) : Isolated (axis e) ↔ Predicate e := by
  constructor
  · rintro ⟨_,δ,hδ,h⟩
    by_contra hne
    let z := (δ/2:ℝ) * Complex.I
    have hz : ‖z‖ = δ/2 := by simp [z,Real.norm_eq_abs,abs_of_pos hδ]
    have h0 := h z (by rw [hz]; exact half_lt_self hδ)
      (by apply Complex.ext <;> simp [axis,z,on_diverge hne])
    rw [h0,norm_zero] at hz
    exact (half_pos hδ).ne hz
  · intro he
    obtain ⟨k,hk⟩ := (halts_iff_first e).mp he
    refine ⟨by apply Complex.ext <;> simp [axis],1,zero_lt_one,fun z _ hz => ?_⟩
    by_contra hn
    have hp : 0 < series e (‖z‖^2) := by rw [on_first hk]; positivity
    apply hn
    apply Complex.ext
    · have hre := congrArg Complex.re hz
      exact hre
    · exact (mul_eq_zero.mp (show series e (‖z‖^2) * z.im = 0 from
        congrArg Complex.im hz)).resolve_left hp.ne'

theorem isolation_complete :
    Interpolation.TaylorData (series (K := ℂ)) ∧
      Complete REPred (fun e => Isolated (axis e)) ∧
      ¬ ComputablePred (fun e => Isolated (axis e)) := by
  simp only [axis_iff]
  exact ⟨local_program,predicate_re_complete,predicate_not_computable⟩

end Plane.Taylor
