import Plane.SampleBox
import Plane.Attractive

/-!
# Certified rational-grid values of the inverted fields

Inversion maps a rational point to another rational point. The rational
reciprocal takes zero to zero, in agreement with the inversion convention.
The original sine formulas can therefore be evaluated at the exact image.
-/
noncomputable section
namespace Plane.Pole
open Euler.Net Scalar.Numeric Evolution
open Escape (coords EscapeFamily Formula field scaled inverted brakeSpeed)
open Return.Focus (Evaluable)

namespace Sample

private def reciprocal (i : ℕ) : QCode :=
  let u := unpack i
  invQ (addQ (mulQ u.1 u.1) (mulQ u.2 u.2))

private def image (i : ℕ) : ℕ :=
  let u := unpack i
  Encodable.encode (mulQ (reciprocal i) u.1, mulQ (reciprocal i) u.2)

private theorem reciprocal_pr : Primrec reciprocal := by
  have hx := Primrec.fst.comp unpack_pr
  have hy := Primrec.snd.comp unpack_pr
  exact invQ_pr.comp (addQ_pr.comp (mulQ_pr.comp hx hx) (mulQ_pr.comp hy hy))

private theorem image_pr : Primrec image :=
  Primrec.encode.comp ((mulQ_pr.comp reciprocal_pr (Primrec.fst.comp unpack_pr)).pair
    (mulQ_pr.comp reciprocal_pr (Primrec.snd.comp unpack_pr)))

private theorem norm_sq (p : Pt) : ‖coords.symm p‖^2 = p 0 * p 0 + p 1 * p 1 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  rfl

private theorem reciprocal_eq (i : ℕ) :
    val (reciprocal i) = (‖coords.symm (pt i)‖^2)⁻¹ := by
  simp only [reciprocal,inv_val,add_val,mul_val,norm_sq,pt_zero,pt_one]

private theorem image_eq (i : ℕ) : pt (image i) = coords (invPoint (coords.symm (pt i))) := by
  rw [invPoint_def,map_smul,coords.apply_symm_apply]
  funext j
  fin_cases j <;> simp only [image,Pi.smul_apply,smul_eq_mul,Fin.zero_eta,Fin.mk_one,
    pt_zero,pt_one,unpack_encode,mul_val,reciprocal_eq]

private theorem brake : Evaluable (fun _ p => brakeSpeed (invPoint (coords.symm p))) := by
  have hr : Evaluable (fun _ p => (‖coords.symm p‖ ^ 2)⁻¹) :=
    Evaluable.rational reciprocal_pr reciprocal_eq
  have h₁ : Evaluable (fun _ _ => 1) := by simpa using Evaluable.nat 1
  simpa only [brakeSpeed,invPoint_norm,inv_pow] using (h₁.sub hr.exp).exp

private theorem substituted {M : ℕ} {H : Formula} (h : EscapeFamily H M) (j : Fin 2) :
    Evaluable (fun e p => field M H e (coords (invPoint (coords.symm p))) j) := by
  obtain ⟨A,hA⟩ := sine_values (h.formula j)
  refine ⟨fun p => A (p.1,image p.2.1,p.2.2), hA.prim.comp
      (Primrec.fst.pair ((image_pr.comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd))),
    ?_, ?_⟩
  · intro e i n hv
    rw [← image_eq i]
    exact hA.sound e (image i) n hv
  · intro e i
    rw [← image_eq i]
    exact hA.conv e (image i)

private theorem scaled_eval {M : ℕ} {H : Formula} (h : EscapeFamily H M) (j : Fin 2) :
    Evaluable (fun e p => coords (scaled coords brakeSpeed M H e
      (invPoint (coords.symm p))) j) := by
  simpa only [scaled,map_smul,coords.apply_symm_apply,Pi.smul_apply,smul_eq_mul]
    using brake.mul (substituted h j)

private theorem component (X : ℂ → ℂ) (p : Pt) (j : Fin 2) :
    coords (invField X (coords.symm p)) j =
      2 * (coords (X (invPoint (coords.symm p))) 0 * p 0 +
        coords (X (invPoint (coords.symm p))) 1 * p 1) * p j -
      (p 0 * p 0 + p 1 * p 1) * coords (X (invPoint (coords.symm p))) j := by
  rw [invField,map_sub,map_smul,map_smul,coords.apply_symm_apply,Pi.sub_apply,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,norm_sq,
    Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
  rfl

end Sample

theorem field_evaluates {H : Formula} {M : ℕ} (h : EscapeFamily H M) (j : Fin 2) :
    ∃ A, Evaluates A (fun e p => coords (inverted brakeSpeed M H e (coords.symm p)) j) := by
  have ha := Sample.scaled_eval h
  have hx := Evaluable.coord 0
  have hy := Evaluable.coord 1
  have hd := ((ha 0).mul hx).add ((ha 1).mul hy)
  have hr := (hx.mul hx).add (hy.mul hy)
  have ht : Evaluable (fun _ _ => 2) := by simpa using Evaluable.nat 2
  simp only [inverted,Sample.component]
  exact ((ht.mul hd).mul (Evaluable.coord j)).sub (hr.mul (ha j))

end Plane.Pole
