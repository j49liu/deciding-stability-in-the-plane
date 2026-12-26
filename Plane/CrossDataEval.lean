import Plane.CrossRadial
import Plane.SampleBox
import Plane.Speed

/-! # Certified grid values for the two crossing families -/
noncomputable section
namespace Plane.Cross
open Euler.Net Scalar.Numeric Filter
open Escape (coords)
open Return.Focus (Evaluable)

theorem Literal.evaluable {H : Height} (hh : Literal H) {f : ℕ → Pt → ℝ}
    (hf : Evaluable f) : Evaluable (fun e p => H e (f e p)) := by
  induction hh with
  | const z => exact sine_values (.const z)
  | param => exact sine_values .param
  | var => exact hf
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g
  | exp _ h => exact h.exp
  | sin _ h =>
    obtain ⟨A,hA⟩ := h
    refine ⟨_,Box.sin_pr.comp hA.prim (Primrec.snd.comp .snd),?_,
      fun e i => (hA.conv e i).sin tendsto_id⟩
    intro e i n hv
    apply Box.Contains.sin _ hv
    apply hA.sound
    simp only [Box.Valid,Box.sin,Bool.and_eq_true] at hv
    exact hv.1

theorem rotate_evaluable {f : ℕ → Pt → ℝ} (hf : Evaluable f) (j : Fin 2) :
    Evaluable (fun e p => coords (((f e p:ℂ) + Complex.I) * coords.symm p) j) := by
  have hx := Evaluable.coord 0
  have hy := Evaluable.coord 1
  fin_cases j
  · change Evaluable (fun e p => (((f e p:ℂ) + Complex.I) * coords.symm p).re)
    simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,zero_add,one_mul]
    exact (hf.mul hx).sub hy
  · change Evaluable (fun e p => (((f e p:ℂ) + Complex.I) * coords.symm p).im)
    simp only [Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,zero_add,one_mul]
    exact (hf.mul hy).add hx

private def sqQ (i : ℕ) := addQ
  (mulQ (unpack i).1 (unpack i).1) (mulQ (unpack i).2 (unpack i).2)

private theorem sqQ_pr : Primrec sqQ := by
  have hx := Primrec.fst.comp unpack_pr
  have hy := Primrec.snd.comp unpack_pr
  exact addQ_pr.comp (mulQ_pr.comp hx hx) (mulQ_pr.comp hy hy)

private theorem sqQ_val (i : ℕ) : val (sqQ i) = ‖coords.symm (pt i)‖^2 := by
  simp only [sqQ,add_val,mul_val,Complex.sq_norm,Complex.normSq_apply]
  rfl

theorem inv_radius_evaluable : Evaluable (fun _ p => (‖coords.symm p‖^2)⁻¹) :=
  Evaluable.rational (invQ_pr.comp sqQ_pr) (fun i => by rw [inv_val,sqQ_val])

variable {U : ℕ → ℕ → Prop} {H : Height} (h : Classified U H)
include h

theorem outside_evaluates (j : Fin 2) :
    Evaluable (fun e p => coords (Radial.field (outside H e) (coords.symm p)) j) := by
  apply rotate_evaluable (f := fun e p => outside H e (‖coords.symm p‖^2))
  have hs : Evaluable (fun _ p => ‖coords.symm p‖^2) := Evaluable.rational sqQ_pr sqQ_val
  have h₀ : Evaluable (fun _ _ => 0) := by simpa using Evaluable.nat 0
  have h₁ : Evaluable (fun _ _ => 1) := by simpa using Evaluable.nat 1
  have hn := ((h.literal.evaluable h₀).sub h₁).inv (fun e _ => (origin_pos h e).ne')
  simp only [outside,div_eq_mul_inv]
  exact (hs.neg.exp.mul hn).neg.mul ((h.literal.evaluable hs).sub h₁)

theorem inside_evaluates {σ : ℝ} (hσ : Evaluable (fun _ _ => σ)) (j : Fin 2) :
    Evaluable (fun e p => coords (Radial.field (inside H e σ) (coords.symm p)) j) := by
  apply rotate_evaluable (f := fun e p => inside H e σ (‖coords.symm p‖^2))
  have hi := inv_radius_evaluable
  have h₁ : Evaluable (fun _ _ => 1) := by simpa using Evaluable.nat 1
  have h₂ := hi.mul hi
  have hu := ((hσ.mul ((h.literal.evaluable hi).sub h₁)).mul (h₂.mul h₂).neg.exp).zero_at_origin
  convert hu using 1
  funext e p
  by_cases hp : p = 0
  · simp [hp,inside]
  have hn : coords.symm p ≠ 0 := by simpa
  rw [inside,damp_eq _ (by positivity),ite_eq_right hp,← inv_pow (‖coords.symm p‖^2) 4]
  rw [show ∀ r : ℝ, r^4 = r*r*(r*r) by intro r; ring]

end Plane.Cross
