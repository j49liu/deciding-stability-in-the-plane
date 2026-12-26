import Plane.PoleDecideDataSpeed
import Plane.PoleDecideDataGraph
import Plane.PoleDecidePointRE

/-!
# Uniform Taylor data at both poles

The degree is part of the code. Both charts retain the time
rescaling of the complete flow.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart.Rational
open Euler Euler.Net AlgebraicSeries Filter Topology Finset
open Focal.Exact (algebraicNames Known)
open Escape (coords)

namespace Data

private theorem sq (z : Pt) : ‖coords.symm z‖^2 = R z := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [R,pow_two]

private theorem speed_rep :
    Rep (fun e z => speed (degree e) (coords.symm z)) := by
  simp only [speed,sq]
  exact Rep.speed codes.degree_pr

private theorem form_rep {f : ℕ × ℕ → Pt → ℝ} (hf : Rep f) (k : Fin 2) :
    Rep (fun a : ℕ × ℕ => fun z => f a z *
      coords (forms (coeff a.1) a.2 (coords.symm z)) k) := by
  have h : Rep (fun a : ℕ × ℕ => fun z =>
      ∑ i ∈ range (a.2+1), Disk.vec (coeff a.1 a.2 i) k *
        (z 0 ^ i * z 1 ^ (a.2-i) * f a z)) := by
    apply Rep.sum (Primrec.succ.comp .snd)
    have h₁ := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
    have h₂ := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
    exact ((hf.comp .fst).monomial .snd (Primrec.nat_sub.comp h₂ .snd)).mul
      (coeff_known h₁ h₂ .snd k)
  convert h using 1
  funext a z
  rw [forms,map_sum,Finset.sum_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  fin_cases k <;> simp <;> ring

theorem field_rep (k : Fin 2) :
    Rep (fun e z => pointField (field (degree e) (coeff e)) z k) := by
  simp only [pointField,field,plane,map_smul,Pi.smul_apply,smul_eq_mul,map_sum,
    Finset.sum_apply,mul_sum]
  apply Rep.sum_Icc codes.degree_pr
  exact form_rep (speed_rep.comp .fst) k

private def rev (e : ℕ) (z : Pt) (k : Fin 2) :=
  speed (degree e) (coords.symm z) *
    coords (reverseSum (degree e) (forms (coeff e)) (coords.symm z)) k

private theorem reverse_rep (k : Fin 2) : Rep (fun e z => rev e z k) := by
  simp only [rev,reverseSum,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,
    smul_eq_mul,mul_sum,sq]
  apply Rep.sum_Icc codes.degree_pr
  have hu : Primrec (fun a : ℕ × ℕ => degree a.1 - a.2) :=
    Primrec.nat_sub.comp (codes.degree_pr.comp .fst) .snd
  convert form_rep ((speed_rep.comp .fst).radial hu) k using 1
  funext a z
  ring

private theorem infinity_eq (e : ℕ) (z : Pt) (k : Fin 2) :
    pointField (infinity (degree e) (forms (coeff e))) z k =
      R z * rev e z k -
        z k * ((1+1) * (z 0 * rev e z 0 + z 1 * rev e z 1)) := by
  rw [pointField,infinity,map_smul,map_sub,map_smul,map_smul,coords.apply_symm_apply,
    sq,Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  simp only [rev,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,coord_re,coord_im,coord_re',coord_im']
  ring

theorem infinity_rep (k : Fin 2) :
    Rep (fun e z => pointField (infinity (degree e) (forms (coeff e))) z k) := by
  simp only [infinity_eq]
  have h₁ : Rep (fun e z => R z * rev e z k) := by
    simpa only [pow_one] using (reverse_rep k).radial (.const 1)
  have h₂ := ((reverse_rep 0).coord 0).add ((reverse_rep 1).coord 1)
  exact h₁.sub ((h₂.mul ((Known.one _).add (Known.one _))).coord k)

end Data

theorem field_data :
    ∃ g, Isolates.Enumerable g ∧ ∀ e, ∃ A,
      Guess.Untailed g e A (pointField (field (degree e) (coeff e))) :=
  Data.untailed (fun e => by simp [pointField,zero]) Data.field_rep

theorem infinity_data :
    ∃ g, Isolates.Enumerable g ∧ ∀ e, ∃ A,
      Guess.Untailed g e A (pointField (infinity (degree e) (forms (coeff e)))) :=
  Data.untailed (fun e => by simp [pointField]) Data.infinity_rep

end Plane.Evolution.PolynomialChart.Rational
