import Plane.JointData

/-! # Rational sample and tube estimates for the auxiliary escape field -/
noncomputable section
namespace Plane.Joint
open Approx Euler.Net Evolution
open Escape (coords Formula)

def image (p : Pt) := t p • p

theorem image_eq (p : Pt) : coords (invPoint (coords.symm p)) = image p := by
  rw [invPoint_def,map_smul,coords.apply_symm_apply,Complex.sq_norm,Complex.normSq_apply]
  simp only [image,t,sq]
  rfl

theorem image_ready (j : Fin 2) : Ready (fun _ p => image p j) :=
  Ready.radius.mul (Ready.coord j)

theorem aux_ready {U : ℕ → ℕ → Prop} {H : Formula} (hh : BandScore U H)
    (j : Fin 2) :
    Ready (fun i p => coords (aux H i.unpair.1 (invPoint (coords.symm p))) j) := by
  have hx := image_ready 0
  have hy := image_ready 1
  have h : Ready (fun e p => H e (image p 0) (image p 1)) :=
    Ready.apply_sine hh.syntax_ (X := fun _ => image) image_ready
  have hs := h.reindex (Primrec.fst.comp Primrec.unpair) Nat.unpair_left_le
  have h₁ : Ready (fun _ _ => 1) := by simpa using Ready.num 1
  have h₂ : Ready (fun _ _ => 2) := by simpa using Ready.num 2
  have h₃ : Ready (fun _ _ => 16) := by simpa using Ready.num 16
  have hA : Ready (fun i p => Escape.A (H i.unpair.1 (image p 0) (image p 1))
      (image p 0) (image p 1)) := by
    simp only [Escape.A,div_eq_mul_inv]
    exact ((((h₂.mul hs).sub h₁).mul ((h₁.add hs).inv
      (fun _ _ => le_add_of_nonneg_right (hh.nonneg _ _ _)))).sub
        (h₂.mul ((h₁.add hy.sqr).inv (fun _ _ => le_add_of_nonneg_right (sq_nonneg _))))).sub
          ((h₃.add hx.sqr).mul hy.sin.sqr)
  have hD : Ready (fun _ p => Escape.D (image p 0) (image p 1)) := by
    simp only [Escape.D,div_eq_mul_inv]
    exact hy.sin.sqr.add (h₁.mul
      ((h₁.add hx.sqr).inv (fun _ _ => le_add_of_nonneg_right (sq_nonneg _))))
  have he (p : Pt) : invPoint (coords.symm p) = coords.symm (image p) := by
    rw [← image_eq,coords.symm_apply_apply]
  simp only [he]
  fin_cases j
  · exact ((hx.mul (h₁.add hy.sqr)).mul (h₁.neg.add (hx.sqr.mul hA)))
  · exact hy.neg.mul hD

end Plane.Joint
