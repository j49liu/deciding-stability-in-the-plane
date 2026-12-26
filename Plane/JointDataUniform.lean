import Plane.JointDataNumerator
import Plane.JointVariation

/-! # Uniform algorithms for every derivative of the joint field -/
noncomputable section
namespace Plane.Joint
open Approx Euler.Net Evolution
open Escape (coords Formula)
open Return.Focus (Evaluable)

def core (H : Formula) (K : ℕ → ℝ → ℝ) (j : Fin 2) (i : ℕ) (p : Pt) :=
  let Y := coords (innerPart H K i p)
  2 * (Y 0 * p 0 + Y 1 * p 1) * p j - (p 0^2 + p 1^2) * Y j

variable {U V : ℕ → ℕ → Prop} {H : Formula} {K : ℕ → ℝ → ℝ}

theorem core_ready (hh : BandScore U H) (hk : Cross.Classified V K) (j : Fin 2) :
    Ready (core H K j) := by
  have ha := (innerPart_ready hh hk).component
  have hx := Ready.coord 0
  have hy := Ready.coord 1
  have hd := ((ha 0).mul hx).add ((ha 1).mul hy)
  have hr := hx.sqr.add hy.sqr
  have ht : Ready (fun _ _ => 2) := by simpa using Ready.num 2
  exact ((ht.mul hd).mul (Ready.coord j)).sub (hr.mul (ha j))

theorem component (H : Formula) (K : ℕ → ℝ → ℝ) (j : Fin 2) (i : ℕ) (p : Pt) :
    coords (jointField H K i (coords.symm p)) j = Real.exp (-(t p)^2) * core H K j i p := by
  have hn : ‖coords.symm p‖^2 = p 0^2 + p 1^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
    rfl
  have hm : ‖invPoint (coords.symm p)‖^2 = t p := by
    rw [invPoint_norm,inv_pow,hn]
    rfl
  have hi (v : ℂ) : inner ℝ (coords.symm p) v = coords v 0 * p 0 + coords v 1 * p 1 := by
    rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
    rfl
  have he : rescaled (K i.unpair.2) (aux H i.unpair.1) (invPoint (coords.symm p)) =
      Real.exp (-(t p)^2) • innerPart H K i p := by
    simpa only [hm,innerPart] using rescaled_formula (K i.unpair.2) (aux H i.unpair.1)
      (invPoint (coords.symm p))
  rw [jointField,invField,he,real_inner_smul_right,hi,hn]
  simp only [core,map_sub,map_smul,coords.apply_symm_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem field_uniform (hh : BandScore U H) (hk : Cross.Classified V K) (j : Fin 2) :
    Uniform (fun i p => coords (jointField H K i (coords.symm p)) j) := by
  have h := core_ready hh hk j
  have hs := smooth hh hk.toData
  apply tabulate (gaussian_damped h.tube
    (fun i => scalar_smooth (hs i).1 j) (fun i => scalar_flat (hs i).1 (hs i).2 j)
    (component H K j))
  simp only [component]
  exact Ready.radius.sqr.neg.eval.exp.mul h.eval

end Plane.Joint
