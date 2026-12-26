import Plane.MarkFactor
import Plane.BlowupLiftTaylor

/-!
# A marked graph survives scalar factors

The product rule on the graph has only one surviving term up to the
marked order. Differentiating in the second coordinate also leaves
every power of the first coordinate untouched.
-/

noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries Filter Topology

variable {A : Jet} {F : Pt → Pt} {m : ℕ} {ψ : ℝ → ℝ}

private theorem Mark.smul_along (hm : Mark A F m ψ) (hf : Expansion A F)
    {U : Pt → ℝ} (hu : AnalyticAt ℝ U 0) (k : Fin 2) {j : ℕ} (hj : j ≤ m) :
    ∀ᶠ x in 𝓝 (0:ℝ), along (U • F) k j ψ x = U ![x,ψ x] * along F k j ψ x := by
  have ht := graph_near hm.analytic hm.zero
  have hv : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i : Fin m, along F k i ψ x = 0 :=
    eventually_all.mpr fun i => hm.vanish k i i.isLt
  filter_upwards [hv,ht.eventually hu.eventually_analyticAt,
    ht.eventually hf.analytic.eventually_analyticAt] with x hx hU hF
  have hy : AnalyticAt ℝ (fun y => (![x,y] : Pt)) (ψ x) := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact analyticAt_id
  have hu' : AnalyticAt ℝ (fun y => U ![x,y]) (ψ x) := hU.comp_of_eq hy rfl
  have hf' : AnalyticAt ℝ (fun y => F ![x,y] k) (ψ x) :=
    ((proj k).analyticAt _).comp (hF.comp_of_eq hy rfl)
  change iteratedDeriv j ((fun y => U ![x,y]) * (fun y => F ![x,y] k)) (ψ x) = _
  rw [iteratedDeriv_mul hu'.contDiffAt hf'.contDiffAt,Finset.sum_eq_single 0]
  · simp [along]
  · intro i _ hi
    have hp := hm.pos
    have hz : iteratedDeriv (j-i) (fun y => F ![x,y] k) (ψ x) = 0 :=
      hx ⟨j-i,by omega⟩
    rw [hz,mul_zero]
  · simp

private theorem factor_partial {N : Pt → Pt} {a : ℕ} {U : Pt → ℝ} (k : Fin 2) (j : ℕ)
    (he : ∀ᶠ z in 𝓝 (0:Pt), N z = (z 0 ^ a * U z) • F z) :
    ∀ᶠ z in 𝓝 (0:Pt), iteratedDeriv j (fun y => N ![z 0,y] k) (z 1) =
      z 0 ^ a * iteratedDeriv j (fun y => (U • F) ![z 0,y] k) (z 1) := by
  filter_upwards [he.eventually_nhds] with z hz
  have ht : Tendsto (fun y => (![z 0,y] : Pt)) (𝓝 (z 1)) (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_id
  have hh : (fun y => N ![z 0,y] k) =ᶠ[𝓝 (z 1)]
      (fun y => z 0 ^ a * (U • F) ![z 0,y] k) := by
    filter_upwards [ht.eventually hz] with y hy
    rw [hy]
    exact mul_assoc _ _ _
  rw [hh.iteratedDeriv_eq,iteratedDeriv_const_mul_field]

theorem Mark.tip (hm : Mark A F m ψ) (hf : Expansion A F)
    {N : Pt → Pt} {a : ℕ} {U : Pt → ℝ} (hu : AnalyticAt ℝ U 0) (hn : U 0 ≠ 0)
    (he : ∀ᶠ z in 𝓝 (0:Pt), N z = (z 0 ^ a * U z) • F z) : HasTip N := by
  obtain ⟨k,hk⟩ : ∃ k, A (0,m) k ≠ 0 := by
    by_contra! h
    exact hm.regular (funext h)
  obtain ⟨B,hB⟩ := BlowupLift.Taylor.of_analytic (hu.smul hf.analytic)
  have hp := hm.pos
  refine ⟨a,m-1,k,_,ψ,hB.partial_analytic k (m-1),factor_partial k (m-1) he,
    ?_,hm.analytic,hm.zero,?_,?_⟩
  · have hh := (hm.smul_along hf hu k (j := m) le_rfl).self_of_nhds
    have hid : (![0,0] : Pt) = 0 := by funext i; fin_cases i <;> rfl
    rw [along,along,hm.zero,hid,hf.axis_deriv] at hh
    change deriv (iteratedDeriv (m-1) (fun y => (U • F) ![0,y] k)) 0 ≠ 0
    rw [← iteratedDeriv_succ,Nat.sub_add_cancel hp,hh]
    exact mul_ne_zero hn (mul_ne_zero (by positivity) hk)
  · filter_upwards [hm.smul_along hf hu k (j := m-1) (by omega),
      hm.vanish k (m-1) (by omega)] with x hx hz
    exact hx.trans (by rw [hz,mul_zero])
  · have ht := graph_near hm.analytic hm.zero
    filter_upwards [ht.eventually he,ht.eventually (hm.zero_set hf)] with x hx hz
    rw [hx,hz.mpr rfl,smul_zero]

theorem HasTip.detects (h : HasTip F) : ¬ Avoids (some false) F := by
  obtain ⟨_,_,_,_,ψ,_,_,_,hψ,h₀,_,hz⟩ := h
  intro ha
  have he : ∀ᶠ x in 𝓝 (0:ℝ), x = 0 := by
    filter_upwards [(graph_near hψ h₀).eventually ha,hz] with x hx hh
    by_contra hn
    exact hx ⟨hn,by simp⟩ hh
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨x,hx,hxr⟩ := exists_between hr
  exact hx.ne' (hs (by simpa [abs_of_pos hx]))

end Plane.Resolve
