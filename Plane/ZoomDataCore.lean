import Plane.Zoom
import Plane.ApproxDamp
import Plane.ProbeCoords

/-! # Polynomial control of the dilated field after inversion

The coordinate change contributes one inverse scale at the input
and one scale at the output. Only the input scale needs a lower bound.
-/

noncomputable section
namespace Plane.Escape.Zoom
open Evolution
open Approx (Tube weight t)

def pulled (H : Formula) (M d e : ℕ) (p : Pt) : Pt :=
  ((2:ℝ)^M * size d e) • field M H e ((size d e)⁻¹ • (t p • p))

def core (H : Formula) (M d : ℕ) (j : Fin 2) (e : ℕ) (p : Pt) :=
  let v := pulled H M d e p
  2 * (p 0 * v 0 + p 1 * v 1) * p j - (p 0 * p 0 + p 1 * p 1) * v j

private theorem norm_sq (p : Pt) : ‖coords.symm p‖^2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  rfl

private theorem inner_coords (p q : Pt) :
    inner ℝ (coords.symm p) (coords.symm q) = p 0 * q 0 + p 1 * q 1 := by
  rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  change q 0 * p 0 - q 1 * (-p 1) = _
  ring

theorem family_eq (H : Formula) (M d : ℕ) (j : Fin 2) (e : ℕ) (p : Pt) :
    coords (family H M d e (coords.symm p)) j =
      Real.exp (1 - Real.exp (t p)) * core H M d j e p := by
  have hi : coords (invPoint (coords.symm p)) = t p • p := by
    rw [invPoint_def,map_smul,norm_sq,coords.apply_symm_apply]
    rfl
  have hb : brakeSpeed (invPoint (coords.symm p)) = Real.exp (1 - Real.exp (t p)) := by
    rw [brakeSpeed,invPoint_norm,inv_pow,norm_sq]
    rfl
  have hf : source H M d e (invPoint (coords.symm p)) =
      Real.exp (1 - Real.exp (t p)) • coords.symm (pulled H M d e p) := by
    rw [source,scaled,speed,symm_apply,chart_apply,hi,hb,pulled,map_smul,
      smul_smul,smul_smul,mul_right_comm,mul_comm ((2:ℝ)^M * size d e),smul_smul]
  rw [family,invField,hf,real_inner_smul_right,inner_coords,norm_sq]
  simp only [map_sub,map_smul,coords.apply_symm_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,core]
  ring

theorem core_tube {H : Formula} {M : ℕ} (h : EscapeFamily H M) (d : ℕ) (j : Fin 2) :
    Tube Approx.D Approx.radial (core H M d j) := by
  have hs : Tube Approx.D Approx.radial (fun e _ => size d e) :=
    ((Tube.const weight 1).add weight (Tube.param weight)).pow weight d
  have hi : Tube Approx.D Approx.radial (fun e _ => (size d e)⁻¹) := by
    apply hs.inv weight
    exact ⟨0,fun c _ => by simpa using (one_le_size d c.1).trans (le_abs_self _)⟩
  have hv (i : Fin 2) : Tube Approx.D Approx.radial (fun e p => pulled H M d e p i) :=
    ((Tube.const weight ((2:ℝ)^M)).mul weight hs).mul weight (Tube.subst weight (g := fun e p => (size d e)⁻¹ • (t p • p)) (h.formula i)
      (fun k => hi.mul weight (Approx.reciprocal.mul weight (Tube.coord weight k))))
  have hx := Tube.coord weight 0
  have hy := Tube.coord weight 1
  have hd := (hx.mul weight (hv 0)).add weight (hy.mul weight (hv 1))
  have hr := (hx.mul weight hx).add weight (hy.mul weight hy)
  exact (((Tube.const weight 2).mul weight hd).mul weight (Tube.coord weight j)).sub
    weight (hr.mul weight (hv j))

end Plane.Escape.Zoom
