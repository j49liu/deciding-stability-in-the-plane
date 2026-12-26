import Plane.GrowthSquare
import Plane.Isolates

/-!
# The planar isolated-zero Łojasiewicz inequality

Apply the scalar inequality to the sum of squares. In the resulting
neighborhood the norm of the field is at most one, so the sum of squares
is at most twice the norm of the field.
-/

noncomputable section
namespace Plane.Isolates
open Euler.Net Topology Filter

private def chart : (ℝ × ℝ) ≃L[ℝ] Pt :=
  (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv

private theorem chart_norm (z : ℝ × ℝ) : ‖chart z‖ = ‖z‖ := by
  rw [norm_point,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rfl

private def squares (u : Pt) := (u 0)^2 + (u 1)^2

private theorem squares_zero {u : Pt} (h : squares u = 0) : u = 0 := by
  unfold squares at h
  have h₁ : u 0 = 0 := by nlinarith [sq_nonneg (u 1)]
  have h₂ : u 1 = 0 := by nlinarith [sq_nonneg (u 0)]
  ext i
  fin_cases i
  · exact h₁
  · exact h₂

private theorem squares_upper {u : Pt} (hu : ‖u‖ ≤ 1) : |squares u| ≤ 2*‖u‖ := by
  have h (i : Fin 2) : u i ^ 2 ≤ ‖u‖ := by
    have h₁ := norm_le_pi_norm u i
    rw [Real.norm_eq_abs] at h₁
    exact (sq_le_sq.mpr (h₁.trans (le_abs_self ‖u‖))).trans
      (by nlinarith [norm_nonneg u])
  rw [squares,abs_of_nonneg (by positivity),two_mul]
  exact add_le_add (h 0) (h 1)

theorem lojasiewicz : Lojasiewicz := by
  intro F ha hi
  obtain ⟨hz,r,hr,h⟩ := hi
  let g (z : ℝ × ℝ) := squares (F (chart z))
  have hc : AnalyticAt ℝ (F ∘ chart) (0,0) :=
    ha.comp_of_eq (chart.toContinuousLinearMap.analyticAt _) (map_zero chart)
  have hcoord (i : Fin 2) : AnalyticAt ℝ (fun z => F (chart z) i) (0,0) :=
    ((ContinuousLinearMap.proj i : Pt →L[ℝ] ℝ).analyticAt _).comp hc
  have hg : AnalyticAt ℝ g (0,0) := ((hcoord 0).pow 2).add ((hcoord 1).pow 2)
  have hzero : chart (0,0) = 0 := map_zero chart
  have h₀ : g (0,0) = 0 := by simp [g,hzero,hz,squares]
  have hnear : Plane.Growth.Alone g := by
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨r,hr,fun z hdist he => ?_⟩
    have hu : ‖chart z‖ < r := by
      rw [chart_norm]
      exact (dist_zero_right z).symm.trans_lt hdist
    exact chart.injective ((h _ hu (squares_zero he)).trans hzero.symm)
  obtain ⟨n,hn⟩ := Plane.Growth.plane hg h₀ hnear
  have hu : ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), ‖F (chart z)‖ < 1 :=
    hc.continuousAt.norm.tendsto.eventually (gt_mem_nhds (by simp [hzero,hz]))
  obtain ⟨δ,hδ,hmin⟩ := Metric.eventually_nhds_iff.mp (hn.and hu)
  refine ⟨n,1/2,by norm_num,δ,hδ,fun z _ hδ' => ?_⟩
  obtain ⟨x,rfl⟩ := chart.surjective z
  rw [chart_norm] at hδ' ⊢
  have hx := hmin (show dist x (0,0) < δ from (dist_zero_right x).trans_lt hδ')
  linarith [hx.1.trans (squares_upper hx.2.le)]

/-- With the planar analytic inequality proved, only the finite real
algebraic decision procedure and the coefficient graphs remain as inputs. -/
theorem isolation_of_rcf {v : Read} {g : Graph} (hr : RCF v) (hg : Enumerable g)
    {D : ℕ → Prop} {X : ℕ → Pt → Pt} (h : ∀ e, D e → ∃ p, Program v g e (X e) p) :
    Upper REPred D (fun e => Isolated (X e)) :=
  isolation_upper lojasiewicz hr hg h

end Plane.Isolates
