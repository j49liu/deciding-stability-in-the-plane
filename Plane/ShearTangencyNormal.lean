import Plane.ShearTangencyAxis

/-! # The normal to the implicit graph away from the exceptional divisor -/

noncomputable section
namespace Plane.Foliate.Route
open Euler.Net Filter Topology
open Branch (Chart path graph_tends vertical normal)

variable {e a : ℕ} {v : ℕ → Pt → ℝ} {Q : Chain.Poly} {P : Pt → ℝ} {ψ : ℝ → ℝ}

def normalX (R : Pt → ℝ) (ψ : ℝ → ℝ) (x : ℝ) :=
  deriv (fun t => R ![t,ψ x]) x

def normalY (R : Pt → ℝ) (ψ : ℝ → ℝ) (x : ℝ) :=
  deriv (fun y => R ![x,y]) (ψ x)

private theorem ysection (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (![x,t]:Pt)) vertical y := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  exact hasDerivAt_id' _

private theorem normal_relation (h : Chart e Q a v P ψ) :
    ∀ᶠ x in 𝓝 (0:ℝ), normalX (Chain.eval v Q) ψ x +
      deriv ψ x * normalY (Chain.eval v Q) ψ x = 0 := by
  have ht := graph_tends h
  have ha : AnalyticAt ℝ (Chain.eval v Q) 0 := h.system.poly Q
  have he : (Chain.eval v Q ∘ path ψ) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    filter_upwards [ht.eventually h.factor,h.solves] with x hx hp
    exact hx.trans (by rw [hp,mul_zero])
  filter_upwards [ht.eventually ha.eventually_analyticAt,h.curve.eventually_analyticAt,
    he.deriv] with x hx hp hd
  let u : Pt := ![1,0]
  have hh : HasDerivAt (fun t : ℝ => (![t,ψ x]:Pt)) u x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id' _
    exact hasDerivAt_const _ _
  have hh' : HasDerivAt (path ψ) (u + deriv ψ x • vertical) x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [path,u,vertical]
    · exact hasDerivAt_id' _
    exact hp.differentiableAt
  have hf := hx.differentiableAt.hasFDerivAt
  have hu : normalX (Chain.eval v Q) ψ x = fderiv ℝ (Chain.eval v Q) (path ψ x) u :=
    (hf.comp_hasDerivAt (f := fun t => (![t,ψ x]:Pt)) x hh).deriv
  have hv : normalY (Chain.eval v Q) ψ x = fderiv ℝ (Chain.eval v Q) (path ψ x) vertical :=
    (hf.comp_hasDerivAt (f := fun t => (![x,t]:Pt)) (ψ x) (ysection x (ψ x))).deriv
  rw [hu,hv,← smul_eq_mul,← map_smul,← map_add,← (hf.comp_hasDerivAt x hh').deriv,
    hd,deriv_const]

private theorem normal_vertical (h : Chart e Q a v P ψ) :
    ∀ᶠ x in 𝓝 (0:ℝ), normalY (Chain.eval v Q) ψ x = x^a * normal P ψ x := by
  have ht := graph_tends h
  filter_upwards [ht.eventually h.factor.eventually_nhds,
    ht.eventually h.analytic.eventually_analyticAt] with x hx hp
  have hs := ysection x (ψ x)
  have he : (fun y => Chain.eval v Q ![x,y]) =ᶠ[𝓝 (ψ x)]
      fun y => x^a * P ![x,y] := hs.continuousAt.tendsto.eventually hx
  have hd : HasDerivAt (fun y => P ![x,y]) (normal P ψ x) (ψ x) :=
    hp.differentiableAt.hasFDerivAt.comp_hasDerivAt (ψ x) hs
  exact (he.deriv_eq).trans (hd.const_mul _).deriv

theorem graph_normal (h : Chart e Q a v P ψ) :
    (∀ᶠ x in 𝓝 (0:ℝ), normalX (Chain.eval v Q) ψ x +
      deriv ψ x * normalY (Chain.eval v Q) ψ x = 0) ∧
    ∀ᶠ x in 𝓝[≠] (0:ℝ), normalY (Chain.eval v Q) ψ x ≠ 0 := by
  refine ⟨normal_relation h,?_⟩
  have hn : normal P ψ 0 ≠ 0 := by
    simpa only [Branch.unitSeries,Branch.jet_const] using h.unit
  filter_upwards [(normal_vertical h).filter_mono nhdsWithin_le_nhds,
    (h.normal_analytic.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hx hu hne
  rw [hx]
  exact mul_ne_zero (pow_ne_zero _ hne) hu

end Plane.Foliate.Route
