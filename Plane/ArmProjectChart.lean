import Plane.ResolveCompact

/-! # Local coordinates for projecting the terminal graphs -/

noncomputable section
namespace Plane.Resolve.Arm
open Euler.Net AlgebraicSeries BlowupJet Filter Topology

variable {s r : Bool} {c d : ℝ}

theorem chart_zero (s : Bool) (c : ℝ) : chart s c 0 = 0 := by
  funext i
  cases s <;> fin_cases i <;> simp [chart]

theorem chart_analytic (s : Bool) (c : ℝ) : AnalyticAt ℝ (chart s c) 0 := by
  apply AnalyticAt.pi
  intro k
  have h₀ := (ContinuousLinearMap.proj 0 : Pt →L[ℝ] ℝ).analyticAt (0:Pt)
  have h₁ := (ContinuousLinearMap.proj 1 : Pt →L[ℝ] ℝ).analyticAt (0:Pt)
  have hv := h₀.fun_mul (h₁.fun_add (analyticAt_const (v := c)))
  cases s <;> fin_cases k <;> first | exact h₀ | exact hv

private theorem same (s : Bool) (c d : ℝ) :
    ∀ᶠ p in 𝓝 ((0,0) : Pt × Pt), p.1 0 ≠ 0 →
      chart s c p.1 = chart s d p.2 → c = d ∧ p.1 = p.2 := by
  have hn : ∀ᶠ p in 𝓝 ((0,0) : Pt × Pt), c ≠ d → p.1 1 + c ≠ p.2 1 + d := by
    by_cases h : c = d
    · exact .of_forall fun _ hn => (hn h).elim
    have hc : Continuous (fun p : Pt × Pt => p.1 1 + c - (p.2 1 + d)) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne
      (x := ((0,0) : Pt × Pt)) (y := 0) (by simpa using sub_ne_zero.mpr h)] with p hp _
    exact sub_ne_zero.mp hp
  filter_upwards [hn] with p hp hx he
  have hu : p.1 0 = p.2 0 := by
    cases s <;> first | exact congrFun he 0 | exact congrFun he 1
  have hv : p.1 0 * (p.1 1 + c) = p.2 0 * (p.2 1 + d) := by
    cases s <;> first | exact congrFun he 0 | exact congrFun he 1
  rw [← hu] at hv
  have h := mul_left_cancel₀ hx hv
  have hcd : c = d := by_contra fun hh => hp hh h
  subst d
  refine ⟨rfl,?_⟩
  funext i
  fin_cases i
  · exact hu
  exact add_right_cancel h

private theorem cross (ho : s ≠ r) (hz : c * d = 0) :
    ∀ᶠ p in 𝓝 ((0,0) : Pt × Pt), p.1 0 ≠ 0 → chart s c p.1 ≠ chart r d p.2 := by
  have hc : Continuous (fun p : Pt × Pt => (p.1 1 + c) * (p.2 1 + d)) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne
    (x := ((0,0) : Pt × Pt)) (y := 1) (by simp [hz])] with p hp hx he
  have hu : p.1 0 = p.2 0 * (p.2 1 + d) := by
    cases s <;> cases r <;> first | contradiction | exact congrFun he 0 | exact congrFun he 1
  have hv : p.1 0 * (p.1 1 + c) = p.2 0 := by
    cases s <;> cases r <;> first | contradiction | exact congrFun he 0 | exact congrFun he 1
  apply hp
  apply mul_left_cancel₀ hx
  rw [← mul_assoc,hv,mul_one,← hu]

/-- Distinct centers project to disjoint sets off the exceptional axis
after shrinking both charts. At one center the projection is injective. -/
theorem chart_separation (hc : s = true → c = 0) (hd : r = true → d = 0) :
    ∀ᶠ p in 𝓝 ((0,0) : Pt × Pt), p.1 0 ≠ 0 →
      chart s c p.1 = chart r d p.2 → (s,c) = (r,d) ∧ p.1 = p.2 := by
  by_cases h : s = r
  · subst r
    filter_upwards [same s c d] with p hp hx he
    exact ⟨congrArg (Prod.mk s) (hp hx he).1,(hp hx he).2⟩
  have hz : c * d = 0 := by
    cases s <;> cases r <;> simp_all
  filter_upwards [cross h hz] with p hp hx he
  exact (hp hx he).elim

end Plane.Resolve.Arm
