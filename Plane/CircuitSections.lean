import Plane.CircuitGlue
import Plane.CircuitInvariant

/-! # Section parameters in a blown-up sector -/
noncomputable section
namespace Plane.Foliate.Circuit
open Filter Topology Set BlowupLift BlowupJet

variable {α : Type*}

/-- The label of a section is unchanged under a positive linear change
of the section parameter. -/
structure Labels (α : Type*) where
  tag : (ℝ → ℝ) → α
  scale (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) : tag (fun x => f (a*x)) = tag f

variable (C : Labels α) (L : ℂ → ℝ) (i j : Bool)

def X (t : ℝ) := C.tag (fun x => L ⟨sign i*x,t⟩)
def Y (t : ℝ) := C.tag (fun y => L ⟨t,sign j*y⟩)
def fan (t : ℝ) := C.tag (fun x => L ⟨sign i*x,sign j*(t*x)⟩)

def pull (s : Bool) (c : ℝ) := L ∘ Chart.project ⟨s,c⟩

def Slab (b : Bool) (i j : Bool) (k : α) :=
  (∀ᶠ t in 𝓝[≠] (0:ℝ), (b = true → 0 < sign j*t) → X C L i t = k) ∧
  (b = true → ∀ᶠ t in 𝓝[≠] (0:ℝ), 0 < sign i*t → Y C L j t = k)

def Across (b : Bool) (i j : Bool) := ∃ k, Slab C L b i j k

def slope := sign i * sign j

theorem slope_ne : slope i j ≠ 0 := mul_ne_zero (sign_ne _) (sign_ne _)
theorem retained_sign (i j : Bool) : sign (xor i j) = slope i j := by
  cases i <;> cases j <;> simp [sign,slope]

theorem scale_pos (i : Bool) {t : ℝ} (ht : 0 < t) : 0 < sign i * (sign i*t) := by
  cases i <;> simpa [sign]

theorem pos_shift {v : ℝ} (hv : v ≠ 0) {c : ℝ} :
    Tendsto (fun t => v*(t-c)) (𝓝[≠] c) (𝓝[≠] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have hh : ContinuousAt (fun t => v*(t-c)) c := by fun_prop
    simpa using hh.continuousWithinAt.tendsto (s := {c}ᶜ)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_ne_zero hv (sub_ne_zero.mpr ht)

theorem pos_scale {v : ℝ} (hv : v ≠ 0) :
    Tendsto (fun t => v*t) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
  simpa using (pos_shift hv (c := 0)).mono_left (nhdsGT_le_nhdsNE _)

theorem fan_eq (c t : ℝ) :
    X C (pull L false (slope i j * c)) i (slope i j * (t-c)) = fan C L i j t := by
  apply congrArg C.tag
  funext x
  apply congrArg L
  apply Complex.ext
  · rfl
  change sign i*x * (slope i j*(t-c) + slope i j*c) = sign j*(t*x)
  cases i <;> simp only [slope,sign,Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem fan_of_free {c : ℝ} {j' : Bool}
    (h : Across C (pull L false (slope i j*c)) false i j') :
    ∃ k, Around (fan C L i j) c k := by
  obtain ⟨k,hk,_⟩ := h
  refine ⟨k,?_⟩
  filter_upwards [(pos_shift (slope_ne i j) (c := c)).eventually hk] with t ht
  rw [← fan_eq C L i j c t]
  exact ht (by simp)

end Plane.Foliate.Circuit
