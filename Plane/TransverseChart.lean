import Plane.TransverseDefs
import Plane.FlowSection
import Plane.FlowDerivative

/-! # A straight segment with positive normal velocity -/

noncomputable section
namespace Plane.Transverse
open Set Filter Metric Topology Evolution

structure Chart (F : ℂ → ℂ) (z : ℂ) where
  φ : ℂ → ℂ
  speed : ℂ → ℝ
  a : ℝ
  b : ℝ
  span : a < b
  center : (φ z).im = 0 ∧ (φ z).re ∈ Ioo a b
  cont : Continuous φ
  inj : Function.Injective φ
  normal : Continuous speed
  bound : ∀ x : ℂ, (φ x).im = 0 → (φ x).re ∈ Ioo a b → 1/2 < speed x
  derivative : ∀ γ : ℝ → ℂ, ∀ t, HasDerivAt γ (F (γ t)) t →
    HasDerivAt (fun s => (φ (γ s)).im) (speed (γ t)) t

variable {F : ℂ → ℂ} {z : ℂ} {f b : Evolution ℂ}

theorem chart_exists (hc : Continuous F) (hz : F z ≠ 0) : Nonempty (Chart F z) := by
  let c := Complex.I / F z
  have hn : c ≠ 0 := div_ne_zero Complex.I_ne_zero hz
  let φ (x : ℂ) := c * (x - z)
  let speed (x : ℂ) := (c * F x).im
  let inv (r : ℝ) := (r:ℂ)/c + z
  have hs : Continuous speed := by unfold speed; fun_prop
  have hy : 1/2 < speed (inv 0) := by
    rw [show inv 0 = z by simp [inv],show speed z = Complex.I.im from
      congrArg Complex.im (div_mul_cancel₀ Complex.I hz)]
    norm_num
  have hi : Continuous inv := by unfold inv; fun_prop
  obtain ⟨δ,hδ,hv⟩ := Metric.eventually_nhds_iff.mp
    ((hs.comp hi).continuousAt.eventually (lt_mem_nhds hy))
  refine ⟨⟨φ,speed,-δ,δ,by linarith,by simp [φ,hδ],by unfold φ;fun_prop,
    fun x y he => sub_left_inj.mp (mul_left_cancel₀ hn he),hs,?_,?_⟩⟩
  · intro x hx h
    have hx' : ((φ x).re:ℂ) = φ x := Complex.ext rfl (by simpa using hx.symm)
    have he : inv (φ x).re = x := by
      rw [show inv (φ x).re = ((φ x).re:ℂ)/c + z from rfl,hx']
      unfold φ
      field_simp
      ring
    have hy' := hv (show dist (φ x).re 0 < δ by
      rw [Real.dist_eq,sub_zero,abs_lt];exact h)
    rwa [Function.comp_apply,he] at hy'
  · intro γ t hd
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hd.sub_const z).const_mul c)

namespace Chart

variable (C : Chart F z)

def carrier := {x : ℂ | (C.φ x).im = 0 ∧ (C.φ x).re ∈ Ioo C.a C.b}

def H (x : ℂ) := (C.φ x).im
def X (x : ℂ) := (C.φ x).re

theorem contH : Continuous C.H := Complex.continuous_im.comp C.cont
theorem contX : Continuous C.X := Complex.continuous_re.comp C.cont

theorem transverse (hd : f.Solves F) (hf : f.ForwardComplete) (x : ℂ)
    (t : ℝ) (ht : 0 ≤ t) (hy : f.run x t ∈ C.carrier) :
    ∀ᶠ s in 𝓝 t, (s < t → C.H (f.run x s) < 0) ∧ (t < s → 0 < C.H (f.run x s)) := by
  have hp : 0 < C.speed (f.run x t) := lt_trans (by norm_num) (C.bound _ hy.1 hy.2)
  have h := C.derivative (f.run x) t (hd x t ht (hf x t ht))
  have he := eventually_nhdsWithin_iff.mp (h.tendsto_slope.eventually (lt_mem_nhds hp))
  filter_upwards [he] with s hs
  by_cases hst : s = t
  · subst s; simp
  have hh := hs hst
  rw [slope_def_field,hy.1,sub_zero] at hh
  constructor
  · intro hlt
    exact (div_pos_iff.mp hh).resolve_left (fun h => (sub_neg.mpr hlt).not_ge h.2.le) |>.1
  · intro hlt
    exact (div_pos_iff.mp hh).resolve_right (fun h => (sub_pos.mpr hlt).not_ge h.2.le) |>.1

end Chart
end Plane.Transverse
