import Plane.MarkPart
import Plane.ResolveCenterFactor

/-! # Vanishing of Taylor rows and analytic divisibility by a coordinate -/
noncomputable section
namespace Plane.Chain
open Euler.Net AlgebraicSeries Filter Topology

private theorem div_vanish {f g : ℝ → ℝ} {a : ℕ} (ha : AnalyticAt ℝ g 0)
    (h : ∀ᶠ x in 𝓝 (0:ℝ), f x = x^a * g x) :
    ∀ j < a, iteratedDeriv j f 0 = 0 := by
  intro j hj
  have he : f =ᶠ[𝓝 0] (fun t => t^a) * g := h
  rw [he.iteratedDeriv_eq j, iteratedDeriv_mul (by fun_prop) ha.contDiffAt]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hia : i < a := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hj
  rw [iteratedDeriv_fun_pow_zero]
  simp [hia.ne]

theorem System.rows_iff {e : ℕ} {v : ℕ → Pt → ℝ} (h : System e v) (A : Poly) (a : ℕ) :
    Rows e A a ↔ ∃ P : Pt → ℝ, AnalyticAt ℝ P 0 ∧
      ∀ᶠ z in 𝓝 (0:Pt), eval v A z = z 0 ^ a * P z := by
  rw [h.rows]
  constructor
  · intro hr
    let f (p : ℝ × ℝ) := eval v A ![p.2,p.1]
    have ht : AnalyticAt ℝ (fun p : ℝ × ℝ => (![p.2,p.1] : Pt)) (0,0) := by
      apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i
      · exact analyticAt_snd
      · exact analyticAt_fst
    have hz : (![0,0] : Pt) = 0 := by funext i; fin_cases i <;> rfl
    have hf : AnalyticAt ℝ f (0,0) := (h.poly A).comp_of_eq ht hz
    obtain ⟨g, hg, he, _⟩ := Resolve.Center.divide hf hr
    have hc : AnalyticAt ℝ (fun z : Pt => (z 1,z 0)) 0 :=
      ((proj 1).analyticAt _).prod ((proj 0).analyticAt _)
    refine ⟨fun z => g (z 1,z 0), hg.comp_of_eq hc rfl, ?_⟩
    filter_upwards [hc.continuousAt.tendsto.eventually he] with z h'
    change eval v A ![z 0,z 1] = z 0 ^ a * g (z 1,z 0) at h'
    rwa [show (![z 0,z 1] : Pt) = z by funext i; fin_cases i <;> rfl] at h'
  · rintro ⟨P, hP, he⟩
    have ht : Tendsto (fun y : ℝ => (![0,y] : Pt)) (𝓝 0) (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro i
      fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_id
    filter_upwards [ht.eventually hP.eventually_analyticAt, ht.eventually he.eventually_nhds]
      with y ha hy
    have hx : AnalyticAt ℝ (fun x : ℝ => (![x,y] : Pt)) 0 := by
      apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i
      · exact analyticAt_id
      · exact analyticAt_const
    exact div_vanish (ha.comp_of_eq hx rfl) (hx.continuousAt.tendsto.eventually hy)

end Plane.Chain
