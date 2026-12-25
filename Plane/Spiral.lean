import Plane.TurnTest
import Plane.Speed
import Plane.FocusFlow

/-! # A section at time 2π without a global existence assumption -/
noncomputable section
namespace Plane.Spiral
open Euler Euler.Net Set Real Evolution
open Escape (coords)
open Cutoff (spin spin_return spin_norm)

def axis (r : ℝ) : Pt := ![r,0]
def P (f : Evolution Pt) (r : ℝ) := ‖f.run (axis r) (2*π)‖

theorem coords_real (r : ℝ) : coords r = axis r := by
  ext i; fin_cases i <;> rfl

theorem axis_norm {r : ℝ} (hr : 0 ≤ r) : ‖axis r‖ = r := by
  simp [norm_point,axis,abs_of_nonneg hr,hr]

structure Angular (F : Pt → Pt) : Prop where
  lip : LocallyLipschitz F
  radial : ∃ b : Pt → ℝ, Continuous b ∧
    ∀ z, coords.symm (F z) = ((b z:ℂ)+Complex.I)*coords.symm z

variable {F : Pt → Pt} {f g : Evolution Pt} {z : Pt} {T : ℝ}
  (ha : Angular F) (hf : Traces f F)

theorem Angular.zero (ha : Angular F) : F 0 = 0 := by
  obtain ⟨_,_,h⟩ := ha.radial
  apply coords.symm.injective
  simp [h]

include ha hf in
theorem rotation (ht : 0 ≤ T) (hl : f.live z T) :
    ∃ u : ℝ, 0 < u ∧ coords.symm (f.run z T) = spin u T * coords.symm z := by
  obtain ⟨b,hb,hF⟩ := ha.radial
  let a (t : ℝ) := b (f.run z (projIcc 0 T ht t))
  have hc : Continuous a :=
    hb.comp ((continuous_run hl).domRestrict.comp continuous_projIcc)
  let v (t : ℝ) := Complex.ofReal (∫ s in (0:ℝ)..t, a s) + t*Complex.I
  let X (t : ℝ) := coords.symm (f.run z t)
  let W (t : ℝ) := X t * Complex.exp (-v t)
  have hd (t : ℝ) (ht' : t ∈ uIcc 0 T) : HasDerivAt W 0 t := by
    rw [uIcc_of_le ht] at ht'
    have h₁ := coords.symm.hasFDerivAt.comp_hasDerivAt t
      (hf z t ht'.1 (live_mono hl ht'))
    change HasDerivAt X (coords.symm (F (f.run z t))) t at h₁
    rw [hF] at h₁
    have h₂ := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    have h₃ : HasDerivAt v ((b (f.run z t):ℂ)+Complex.I) t := by
      simpa only [v,show a t = b (f.run z t) by simp [a,projIcc_of_mem ht ht'],
        Complex.ofReal_one,one_mul] using h₂.ofReal_comp.fun_add
        ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I)
    convert! h₁.mul h₃.neg.cexp using 1
    simp only [Pi.neg_apply,X]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const)
  have h₀ : W 0 = coords.symm z := by simp [W,v,X,f.start]
  have hT : W T = coords.symm z := (sub_eq_zero.mp (by simpa using he.symm : W T-W 0=0)).trans h₀
  refine ⟨exp (∫ s in (0:ℝ)..T, a s),exp_pos _,?_⟩
  rw [← hT,spin,Complex.ofReal_exp,← Complex.exp_add]
  change X T = Complex.exp (v T) * (X T * Complex.exp (-v T))
  rw [mul_left_comm,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]

end Plane.Spiral
