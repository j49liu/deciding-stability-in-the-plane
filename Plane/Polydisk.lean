import Plane.Attractive
import Plane.FlowFlat

/-! # Complex coordinates for the inversion formula -/
noncomputable section
namespace Plane.Pole
open Escape Evolution Gevrey

abbrev Space := Fin 2 → ℂ

def embed : ℂ →L[ℝ] Space := ContinuousLinearMap.pi
  fun i => Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp coords.toContinuousLinearMap)

theorem coord (z : ℂ) (i : Fin 2) : embed z i = (coords z i : ℂ) := rfl

theorem component_bound (i : Fin 2) (z : ℂ) : ‖embed z i‖ ≤ ‖z‖ := by
  rw [coord,Complex.norm_real,Real.norm_eq_abs]
  fin_cases i
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

theorem norm_embed : ‖embed‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => component_bound i z

def square (w : Space) := w 0 * w 0 + w 1 * w 1
def reciprocal (w : Space) := (square w)⁻¹
def image (w : Space) (i : Fin 2) := reciprocal w * w i

theorem sq_real (z : ℂ) : square (embed z) = ((‖z‖^2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_mul]
  rfl

theorem image_real (z : ℂ) (i : Fin 2) : image (embed z) i = (coords (invPoint z) i : ℂ) := by
  rw [image,reciprocal,sq_real,invPoint_def,map_smul,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_inv,coord]

def R (w : Space) := w 0 + w 1 * Complex.I
def B (a b : Space → ℂ) (w : Space) :=
  2 * (w 0 * a w + w 1 * b w) * R w + (-1) * square w * (a w + b w * Complex.I)

def extend (a b : Space → ℂ) (w : Space) := Complex.exp (1-Complex.exp (reciprocal w)) * B a b w


theorem restrict {M e : ℕ} {H : Formula} {a b : Space → ℂ}
    (ha : ∀ z, a (embed z) = (field M H e (coords (invPoint z)) 0 : ℂ))
    (hb : ∀ z, b (embed z) = (field M H e (coords (invPoint z)) 1 : ℂ)) :
    extend a b ∘ embed = inverted brakeSpeed M H e := by
  funext z
  let y := coords.symm (field M H e (coords (invPoint z)))
  have hy : a (embed z) = (y.re : ℂ) := ha z
  have hy' : b (embed z) = (y.im : ℂ) := hb z
  have hr : R (embed z) = z := Complex.re_add_im z
  have hh : embed z 0 * a (embed z) + embed z 1 * b (embed z) = (inner ℝ z y : ℂ) := by
    rw [hy,hy',Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    change (z.re : ℂ)*y.re + z.im*y.im = ((y.re*z.re-y.im*(-z.im) : ℝ) : ℂ)
    push_cast
    ring
  rw [Function.comp_apply,extend,B,hh,hy,hy',hr,Complex.re_add_im,reciprocal,sq_real]
  change _ = (2 * inner ℝ z (brakeSpeed (invPoint z) • y)) • z -
    ‖z‖ ^ 2 • (brakeSpeed (invPoint z) • y)
  rw [real_inner_smul_right,brakeSpeed,invPoint_norm,inv_pow]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_ofNat]
  ring

def U (z : ℂ) := 1+(‖z‖⁻¹)^2
def D := {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1}

theorem large (z : ℂ) (hz : z ∈ D) : 2 ≤ U z := by
  have h := one_le_inv₀ (norm_pos_iff.mpr hz.1) |>.mpr hz.2.le
  unfold U
  nlinarith

theorem close_bound {u : ℝ} (hu : 2 ≤ u) {w : ℂ} (hw : ‖w - ((u-1:ℝ):ℂ)‖ ≤ 1/4) :
    ‖Complex.exp (1-Complex.exp w)‖ ≤ Real.exp 1 * damping (1/4) u := by
  have hr := (Complex.abs_re_le_norm _).trans hw
  have hi := (Complex.abs_im_le_norm _).trans hw
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hr hi
  have hh : 1/4*u ≤ w.re := by linarith [(abs_le.mp hr).1]
  have hc : 1/4 ≤ Real.cos w.im := by
    nlinarith [show 1-w.im^2/2 ≤ Real.cos w.im from Real.one_sub_sq_div_two_le_cos,sq_abs w.im,abs_nonneg w.im]
  rw [Complex.norm_exp,Complex.sub_re,Complex.one_re,Complex.exp_re,damping,← Real.exp_add,
    Real.exp_le_exp]
  linarith [mul_le_mul (Real.exp_le_exp.mpr hh) hc (by norm_num) (Real.exp_pos _).le]

end Plane.Pole
