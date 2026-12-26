import Plane.ResolveCenterFactor
import Plane.ResolveBranches

/-!
# Marked terminal charts

Straighten the graph and divide all components by the same power of
its defining function. The quotient at the origin is exactly the
first nonzero coefficient on the vertical axis.
-/

noncomputable section
namespace Plane.Resolve.Mark
open Euler.Net AlgebraicSeries Filter Topology

variable {A : Jet} {F : GermMap} {m : ℕ} {ψ : ℝ → ℝ}

private def rect (F : GermMap) (ψ : ℝ → ℝ) (k : Fin 2) (p : ℝ × ℝ) :=
  F ![p.1,p.2 + ψ p.1] k

private theorem rect_deriv (F : GermMap) (ψ : ℝ → ℝ) (k : Fin 2) (x : ℝ) (j : ℕ) :
    iteratedDeriv j (fun t => rect F ψ k (x,t)) 0 = along F k j ψ x := by
  unfold along rect
  rw [iteratedDeriv_comp_add_const j (fun t => F ![x,t] k) (ψ x)]
  simp only [zero_add]

private theorem rect_analytic (hm : Mark A F m ψ) (hf : Expansion A F) (k : Fin 2) :
    AnalyticAt ℝ (rect F ψ k) (0,0) := by
  let f (p : ℝ × ℝ) : Pt := ![p.1,p.2 + ψ p.1]
  have h : AnalyticAt ℝ f (0,0) := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact analyticAt_fst
    · exact analyticAt_snd.add (hm.analytic.comp_of_eq analyticAt_fst rfl)
  have hz : f (0,0) = 0 := by funext i; fin_cases i <;> simp [f,hm.zero]
  exact ((proj k).analyticAt _).comp (hf.analytic.comp_of_eq h hz)

private theorem rect_divide (hm : Mark A F m ψ) (hf : Expansion A F) (k : Fin 2) :
    ∃ g : ℝ × ℝ → ℝ, AnalyticAt ℝ g (0,0) ∧ g (0,0) = A (0,m) k ∧
      (∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), rect F ψ k p = p.2^m * g p) := by
  have h : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i : Fin m, along F k i ψ x = 0 :=
    eventually_all.mpr fun i => hm.vanish k i i.isLt
  have hz : ∀ᶠ x in 𝓝 (0:ℝ), ∀ j < m, iteratedDeriv j (fun t => rect F ψ k (x,t)) 0 = 0 := by
    filter_upwards [h] with x hx
    intro j hj
    rw [rect_deriv]
    exact hx ⟨j,hj⟩
  obtain ⟨g,hg,he,hd⟩ := Center.divide (hm.rect_analytic hf k) hz
  refine ⟨g,hg,?_,he⟩
  have hh := hd.self_of_nhds
  rw [rect_deriv,along,hm.zero,hf.axis_deriv] at hh
  exact (mul_left_cancel₀ (by positivity) hh).symm

theorem factor (hm : Mark A F m ψ) (hf : Expansion A F) :
    ∃ U : GermMap, AnalyticAt ℝ U 0 ∧ U 0 = A (0,m) ∧
      (∀ᶠ z in 𝓝 (0:Pt), F z = (z 1 - ψ (z 0))^m • U z) := by
  choose g hg hz he using hm.rect_divide hf
  let f (z : Pt) := (z 0,z 1 - ψ (z 0))
  have ha : AnalyticAt ℝ f 0 :=
    ((proj 0).analyticAt _).prod (((proj 1).analyticAt _).sub
      (hm.analytic.comp_of_eq ((proj 0).analyticAt 0) rfl))
  have hfz : f 0 = (0,0) := by simp [f,hm.zero]
  refine ⟨fun z k => g k (f z),analyticAt_pi_iff.mpr (fun k => (hg k).comp_of_eq ha hfz),?_,?_⟩
  · funext k
    simp only [hfz,hz]
  have ht : Tendsto f (𝓝 0) (𝓝 (0,0)) := hfz ▸ ha.continuousAt.tendsto
  filter_upwards [ht.eventually (eventually_all.mpr he)] with z h
  funext k
  have h' := h k
  have hid : (![z 0,z 1] : Pt) = z := by funext i; fin_cases i <;> rfl
  simp only [rect,f,sub_add_cancel,hid] at h'
  exact h'

theorem zero_set (hm : Mark A F m ψ) (hf : Expansion A F) :
    ∀ᶠ z in 𝓝 (0:Pt), F z = 0 ↔ z 1 = ψ (z 0) := by
  obtain ⟨U,hU,hz,he⟩ := hm.factor hf
  have hn : U 0 ≠ 0 := hz ▸ hm.regular
  filter_upwards [he,hU.continuousAt.eventually_ne hn] with z h hne
  rw [h,smul_eq_zero,or_iff_left hne,pow_eq_zero_iff hm.pos.ne',sub_eq_zero]

end Plane.Resolve.Mark
