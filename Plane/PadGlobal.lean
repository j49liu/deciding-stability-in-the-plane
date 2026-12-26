import Plane.PadSeriesIndex
import Plane.PadSmooth
import Plane.SineSeries

/-! # One complete escape family in each dimension, in three presentations -/
noncomputable section
namespace Plane.Pad
open Euler.Net
open scoped ContDiff

variable {n : ℕ}

/-- All three presentations describe the same family of vector fields. -/
structure EscapeData (F : ℕ → Pt × Extra n → Pt × Extra n) : Prop where
  formula : ∀ i, Sine (fun e x => component i (F e (split x)))
  code : ∀ i, ∃ t : ℕ → Term n, Primrec (fun e => (t e).code) ∧
    ∀ e, (t e).valid ∧ (t e).eval = fun z => component i (F e z)
  entire : ∀ e, ∃ G : (Axis n → ℂ) → Axis n → ℂ, Differentiable ℂ G ∧
    ∀ x : Axis n → ℝ, G (fun i => (x i : ℂ)) = fun i => (component i (F e (split x)) : ℂ)
  taylor : ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e, Power.Accepts (g e) (F e)
  smooth : ∀ e, ContDiff ℝ ∞ (F e)
  tables : SmoothName F
  complete : ∀ e z, ∃ γ, γ 0 = z ∧ IsIntegralCurve γ (fun _ => F e)
  sole : ∀ e z, F e z = 0 ↔ z = 0
  derivative : ∀ e, HasFDerivAt (F e)
    ((-10 : ℝ) • ContinuousLinearMap.id ℝ (Pt × Extra n)) 0
  periodic : ∀ e (γ : ℝ → Pt × Extra n) (T : ℝ), 0 < T → Function.Periodic γ T →
    IsIntegralCurve γ (fun _ => F e) → ∀ t, γ t = 0
  stable : ∀ e, ODE.LS (F e)
  gas : ∀ e, ODE.GAS (F e) ↔ Index.Total e
  complexity : Index.Complete Scalar.PiTwo (fun e => ODE.GAS (F e))

theorem escape_data (n : ℕ) {H : Escape.Formula} {M : ℕ} (h : Escape.EscapeFamily H M) :
    EscapeData (fun e => field n (Escape.field M H e)) := by
  have hs (e : ℕ) : ContDiff ℝ ∞ (Escape.field M H e) :=
    contDiff_pi.mpr fun i => ((h.formula i).analytic e).contDiff
  refine ⟨sine n h.formula,formula_codes n h.formula,?_,?_,fun e => smooth n (hs e),
    smooth_name n hs (fun i => sine_uniform (h.formula i)),fun e => complete n (h.complete e),
    fun e => sole n (h.unique_zero e),fun e => jacobian n (h.derivative e),
    fun e => periodic n (h.periodic e),fun e => (ls n _).mpr (h.stable e),
    fun e => (gas n _).trans (h.gas e),?_⟩
  · intro e
    choose g hg he using fun i => (sine n h.formula i).entire e
    exact ⟨fun z i => g i z,differentiable_pi.mpr hg,fun z => funext fun i => he i z⟩
  · obtain ⟨p,hp⟩ := Series.sine_names h.formula
    obtain ⟨g,hg,hg'⟩ := Power.index (Power.compile n p)
    refine ⟨g,hg,fun e => ⟨(sole n (h.unique_zero e) 0).mpr rfl,?_⟩⟩
    obtain ⟨A,hA⟩ := hp e
    exact ⟨_,hg' _ _ _ (Power.transfer n hA)⟩
  simpa only [gas] using h.complexity

theorem gas_dimensions (n : ℕ) :
    ∃ F : ℕ → Pt × Extra n → Pt × Extra n, EscapeData F := by
  obtain ⟨_,_,h⟩ := Escape.escape_theorem
  exact ⟨_,escape_data n h⟩

/-- Hardness on the full index space of exact Taylor programs.
Every image code names a complete, acyclic field in the displayed family. -/
theorem taylor_hard (n : ℕ) : Hard Scalar.PiTwo (Power.Domain n) (Power.Stable n) := by
  obtain ⟨F,h⟩ := gas_dimensions n
  obtain ⟨g,hg,ha⟩ := h.taylor
  intro Q hQ
  obtain ⟨f,hf,he⟩ := h.complexity.2 Q hQ
  exact ⟨g ∘ f,hg.to_comp.comp hf,fun e => ⟨⟨_,ha _⟩,(he e).trans (ha _).stable.symm⟩⟩

end Plane.Pad
