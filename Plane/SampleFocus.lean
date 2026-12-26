import Plane.SampleBox
import Plane.PredictionSmooth

/-!
# Certified values of the smooth focus and its radial coefficient

At a rational point both the reciprocal squared radius and the argument
of the scores are rational. Only the scores and the outer exponential
need enclosures. At zero the exponential term is replaced by exact zero.
-/
noncomputable section
namespace Plane.Return.Focus
open Euler.Net Scalar.Numeric
open Escape (coords)

theorem coords_norm_sq (p : Pt) : ‖coords.symm p‖^2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  rfl

private def radiusInv (i : ℕ) : QCode :=
  let u := unpack i
  invQ (addQ (mulQ u.1 u.1) (mulQ u.2 u.2))

private def argument (i : ℕ) : QCode :=
  let u := unpack i
  mulQ (mulQ (radiusInv i) (radiusInv i)) (subQ (mulQ u.1 u.1) (mulQ u.2 u.2))

private theorem radiusInv_pr : Primrec radiusInv := by
  have hx := Primrec.fst.comp unpack_pr
  have hy := Primrec.snd.comp unpack_pr
  exact invQ_pr.comp (addQ_pr.comp (mulQ_pr.comp hx hx) (mulQ_pr.comp hy hy))

private theorem argument_pr : Primrec argument := by
  have hx := Primrec.fst.comp unpack_pr
  have hy := Primrec.snd.comp unpack_pr
  exact mulQ_pr.comp (mulQ_pr.comp radiusInv_pr radiusInv_pr)
    (subQ_pr.comp (mulQ_pr.comp hx hx) (mulQ_pr.comp hy hy))

private theorem radiusInv_eq (i : ℕ) : val (radiusInv i) = T (coords.symm (pt i)) := by
  rw [T,coords_norm_sq]
  simp only [radiusInv,inv_val,add_val,mul_val,pt_zero,pt_one,sq,one_div]

private theorem argument_eq (i : ℕ) : val (argument i) = arg (coords.symm (pt i)) := by
  simp only [argument,mul_val,sub_val,radiusInv_eq,arg,sq]
  rfl

private theorem substituted {s : ℕ → ℝ → ℝ} (hs : Sine (fun e (z : Pt) => s e (z 0))) :
    Evaluable (fun e z => s e (arg (coords.symm z))) :=
  Evaluable.sine_at hs argument_pr argument_eq

variable {S H : ℕ → Bool → ℝ → ℝ}
  (hS : ∀ i, Sine (fun e (z : Pt) => S e i (z 0)))
  (hH : ∀ i, Sine (fun e (z : Pt) => H e i (z 0)))
  (hs : ∀ e i x, 0 ≤ S e i x ∧ 0 ≤ H e i x)

include hS hH hs

private theorem score_evaluable (i : Bool) :
    Evaluable (fun e z => score (S e) (H e) i (arg (coords.symm z))) := by
  have hu := substituted (s := fun e => S e i) (hS i)
  have hv := substituted (s := fun e => H e i) (hH i)
  have h₁ : Evaluable (fun _ _ => 1) := by simpa using Evaluable.nat 1
  have hd := (h₁.add hu).inv (fun e z =>
    (add_pos_of_pos_of_nonneg zero_lt_one (hs e i (arg (coords.symm z))).1).ne')
  simpa only [score,value,div_eq_mul_inv] using (hu.mul hd).sub hv

private theorem term_evaluable (i : Bool) :
    Evaluable (fun e z => term (score (S e) (H e) i) (coords.symm z)) := by
  have hr : Evaluable (fun _ z => T (coords.symm z)) :=
    Evaluable.rational radiusInv_pr radiusInv_eq
  have h₄ : Evaluable (fun _ _ => 4) := by simpa using Evaluable.nat 4
  have hw := (hr.mul ((score_evaluable hS hH hs i).sub h₄)).exp.zero_at_origin
  simpa only [term,map_eq_zero_iff _ coords.symm.injective] using hw

theorem coeff_evaluates :
    ∃ A, Evaluates A (fun e p => coeff (score (S e) (H e)) (coords.symm p)) :=
  (term_evaluable hS hH hs false).sub (term_evaluable hS hH hs true)

theorem field_evaluates (j : Fin 2) :
    ∃ A, Evaluates A (fun e p => coords (field (score (S e) (H e)) (coords.symm p)) j) := by
  have hc : Evaluable (fun e p => coeff (score (S e) (H e)) (coords.symm p)) :=
    coeff_evaluates hS hH hs
  have hx := Evaluable.coord 0
  have hy := Evaluable.coord 1
  fin_cases j
  · change Evaluable (fun e p => (field (score (S e) (H e)) (coords.symm p)).re)
    simp only [field,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,zero_add,one_mul]
    exact (hc.mul hx).sub hy
  · change Evaluable (fun e p => (field (score (S e) (H e)) (coords.symm p)).im)
    simp only [field,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,zero_add,one_mul]
    exact (hc.mul hy).add hx

end Plane.Return.Focus
