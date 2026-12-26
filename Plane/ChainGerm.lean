import Plane.ChainRay
import Plane.ChainDiff
import Plane.ChainGrid

/-! # From a system of polynomial differential equations to ray samples -/
noncomputable section
namespace Plane.Chain
open Euler.Net Filter Topology

/-- The two entries of each row give the partial derivatives.
The value at zero of each generator is part of its row. -/
structure System (e : ℕ) (v : ℕ → Pt → ℝ) : Prop where
  analytic : ∀ i, AnalyticAt ℝ (v i) 0
  init : ∀ i, v i 0 = initial e i
  equation : ∀ i, ∀ᶠ z in 𝓝 (0:Pt), ∀ w : Pt,
    fderiv ℝ (v i) z w = w 0 * value (fun j => v j z) (row e i).2.1 +
      w 1 * value (fun j => v j z) (row e i).2.2

def Represents (e : ℕ) (F : Pt → Pt) : Prop :=
  ∃ v, System e v ∧ ∀ᶠ z in 𝓝 (0:Pt), ∀ k, F z k = value (fun i => v i z) (field e k)

variable {e : ℕ} {v : ℕ → Pt → ℝ} {F : Pt → Pt} {A : Resolve.Jet}

theorem System.word (h : System e v) (w : Word) :
    AnalyticAt ℝ (fun z => Chain.word (fun i => v i z) w) 0 := by
  induction w with
  | nil => exact analyticAt_const
  | cons i w ih => simp only [word_cons]; exact (h.analytic i).mul ih

theorem System.poly (h : System e v) (p : Poly) :
    AnalyticAt ℝ (fun z => value (fun i => v i z) p) 0 := by
  induction p with
  | nil => exact analyticAt_const
  | cons w p ih => simp only [value_cons]; exact (h.word w).add ih

theorem Represents.analytic (h : Represents e F) : AnalyticAt ℝ F 0 := by
  obtain ⟨v,hv,he⟩ := h
  exact (AnalyticAt.pi (fun k => hv.poly (field e k))).congr
    (he.mono fun z hz => (funext hz).symm)

@[simp] theorem ray_zero (s : ℕ) : ray s 0 = 0 := by ext i; fin_cases i <;> simp [ray]

theorem ray_diff (s : ℕ) (x : ℝ) : HasDerivAt (ray s) (ray s 1) x := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_id' x
  · exact (hasDerivAt_id' x).mul_const (s:ℝ)

theorem ray_tends (s : ℕ) : Tendsto (ray s) (𝓝 0) (𝓝 0) := by
  simpa only [ray_zero] using (ray_diff s 0).continuousAt.tendsto

theorem System.on_ray (h : System e v) (s i : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun t => v i (ray s t))
      (value (fun j => v j (ray s t)) (along e s i)) t := by
  filter_upwards [(ray_tends s).eventually (h.equation i),
    (ray_tends s).eventually (h.analytic i).eventually_analyticAt] with t ht ha
  have hd := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t (ray_diff s t)
  rw [ht] at hd
  simpa only [Function.comp_def,along_eq,ray,Matrix.cons_val_zero,Matrix.cons_val_one,
    one_mul] using hd

theorem Represents.samples (h : Represents e F) (hf : Resolve.Expansion A F) :
    Samples e A := by
  obtain ⟨v,hv,he⟩ := h
  intro s k n
  have hh := sample_eq (v := fun i t => v i (ray s t))
    (fun i => by rw [ray_zero,hv.init]) (hv.on_ray s) k n
  rw [← hh,← ray_deriv hf]
  have hr : (fun t => value (fun i => v i (ray s t)) (field e k)) =ᶠ[𝓝 0]
      (fun t => F (ray s t) k) := ((ray_tends s).eventually he).mono fun _ ht => (ht k).symm
  exact hr.iteratedDeriv_eq n

end Plane.Chain
