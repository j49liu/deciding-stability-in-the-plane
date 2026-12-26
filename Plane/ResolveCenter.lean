import Plane.ResolveGrowth
import Plane.HitAnalyticImplicit

/-!
# The analytic graph through a multiple zero on a smooth divisor

Along the axis x = 0 the coefficients of the original bivariate series
give each y derivative, including its factorial. If a component first
survives at order m, its derivative of order m − 1 has a simple zero.
The implicit function theorem describes the entire zero germ of this
derivative by a unique analytic graph.
-/

noncomputable section
namespace Plane.Resolve.Expansion
open Euler.Net AlgebraicSeries Filter Topology

variable {A : Jet} {F : Pt → Pt} {m : ℕ} {k : Fin 2}

theorem axis_series (h : Expansion A F) (k : Fin 2) :
    HasFPowerSeriesAt (fun y : ℝ => F ![0,y] k)
      (FormalMultilinearSeries.ofScalars ℝ (fun j => A (0,j) k)) 0 := by
  have ht : Tendsto (fun y : ℝ => (![0,y] : Pt)) (𝓝 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_id
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [ht.eventually h] with y hy
  let u (j : ℕ) : Index := (0,j)
  have hu : Function.Injective u := fun _ _ he => congrArg Prod.snd he
  have hz : ∀ p ∉ Set.range u, term A ![0,y] p = 0 := by
    rintro ⟨i,j⟩ hn
    have hi : i ≠ 0 := fun hi => hn ⟨j,by simp [u,hi]⟩
    simp [term,zero_pow hi]
  have hs := (proj k).hasSum ((hu.hasSum_iff hz).mpr hy)
  rw [zero_add]
  apply hs.congr_fun
  intro j
  change _ = term A ![0,y] (0,j) k
  simp [term]

theorem axis_deriv (h : Expansion A F) (k : Fin 2) (j : ℕ) :
    iteratedDeriv j (fun y : ℝ => F ![0,y] k) 0 = (j.factorial : ℝ) * A (0,j) k := by
  obtain ⟨r,hr⟩ := h.axis_series k
  rw [iteratedDeriv_eq_iteratedFDeriv,← hr.factorial_smul 1 j,nsmul_eq_mul]
  simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff]

private theorem analytic_y {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f (0,0)) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => deriv (fun y => f (p.1,y)) p.2) (0,0) := by
  let ev := ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)
  apply ((ev.analyticAt _).comp hf.fderiv).congr
  filter_upwards [hf.eventually_analyticAt] with p hp
  have hi : HasDerivAt (fun y : ℝ => (p.1,y)) (0,1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id _)
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 hi).deriv.symm

theorem partial_prod (h : Expansion A F) (k : Fin 2) (j : ℕ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => iteratedDeriv j (fun y => F ![p.1,y] k) p.2) (0,0) := by
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero]
    let toPt := (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv
    have ht := h.analytic.comp_of_eq (toPt.analyticAt ((0,0) : ℝ × ℝ))
      (show toPt (0,0) = 0 from map_zero toPt)
    exact ((proj k).analyticAt _).comp ht
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    exact analytic_y ih

theorem partial_analytic (h : Expansion A F) (k : Fin 2) (j : ℕ) :
    AnalyticAt ℝ (fun z : Pt => iteratedDeriv j (fun y => F ![z 0,y] k) (z 1)) 0 :=
  (h.partial_prod k j).comp_of_eq
    (((proj 0).analyticAt 0).prod ((proj 1).analyticAt 0)) rfl

theorem center_curve (h : Expansion A F) (hm : 0 < m)
    (hlo : ∀ i < m, A (0,i) = 0) (hne : A (0,m) k ≠ 0) :
    ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0:ℝ), iteratedDeriv (m-1) (fun y => F ![x,y] k) (ψ x) = 0) ∧
      (∀ᶠ z in 𝓝 (0:Pt), iteratedDeriv (m-1) (fun y => F ![z 0,y] k) (z 1) = 0 ↔
        z 1 = ψ (z 0)) := by
  let f := fun y : ℝ => F ![0,y] k
  have ha := h.partial_prod k (m-1)
  have hz : iteratedDeriv (m-1) f 0 = 0 := by
    unfold f
    rw [h.axis_deriv,hlo _ (by omega)]
    simp
  have hd : HasDerivAt (iteratedDeriv (m-1) f) ((m.factorial:ℝ) * A (0,m) k) 0 := by
    have hx : AnalyticAt ℝ (iteratedDeriv (m-1) f) 0 := by
      rw [iteratedDeriv_eq_iterate]
      exact (h.axis_series k).analyticAt.iterated_deriv _
    have he : deriv (iteratedDeriv (m-1) f) 0 = (m.factorial:ℝ) * A (0,m) k := by
      rw [← iteratedDeriv_succ,Nat.sub_add_cancel hm]
      exact h.axis_deriv k m
    exact he ▸ hx.differentiableAt.hasDerivAt
  obtain ⟨ψ,hψ,hψ₀,hgraph⟩ := Hit.implicit_root ha hz hd
    (mul_ne_zero (by positivity) hne)
  refine ⟨ψ,hψ,hψ₀,?_,?_⟩
  · have ht : Tendsto (fun x => (x,ψ x)) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_id.prodMk_nhds (by simpa [hψ₀] using hψ.continuousAt.tendsto)
    exact (ht.eventually hgraph).mono (fun _ hx => hx.mpr rfl)
  have ht : Tendsto (fun z : Pt => (z 0,z 1)) (𝓝 0) (𝓝 (0,0)) :=
    (continuous_apply 0).continuousAt.tendsto.prodMk_nhds (continuous_apply 1).continuousAt.tendsto
  exact (ht.eventually hgraph).mono fun _ hz => hz.trans eq_comm

end Plane.Resolve.Expansion
