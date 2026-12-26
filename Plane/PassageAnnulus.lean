import Plane.PassageChart
import Plane.WindingAnnulus

/-!
# The polynomial period annulus from analytic dependence at time zero

A time translation transfers analytic dependence between nearby times.
The set of times where dependence is analytic is therefore clopen.
Only the local flow germ at time zero is an input.
-/
noncomputable section
namespace Plane.Passage
open Plane.Transverse Plane.Evolution Set Filter Topology

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {x : ℂ} {s t : ℝ}

theorem add_time (hr : f.Reverses b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (x : ℂ) (s t : ℝ) : signed f b (signed f b (x,s),t) = signed f b (x,s+t) := by
  by_cases ht : 0 ≤ t
  · change splice b f (splice b f x s) t = splice b f x (s+t)
    rw [splice,ite_eq_left ht]
    exact Pole.shift hr.symm hf hb s t ht
  have hn := neg_nonneg.mpr (not_le.mp ht).le
  have h := Pole.shift (x := x) hr.symm hf hb (s+t) (-t) hn
  rw [add_neg_cancel_right] at h
  change splice b f (splice b f x s) t = splice b f x (s+t)
  rw [splice,ite_eq_right ht,← h,(hr.forward _ _ hn (hf _ _ hn)).2]

theorem translate (hr : f.Reverses b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (h : AnalyticAt ℝ (signed f b) (x,t))
    (h' : AnalyticAt ℝ (signed f b) (signed f b (x,t),s-t)) :
    AnalyticAt ℝ (signed f b) (x,s) := by
  let g (p : ℂ × ℝ) := (p.1,p.2 + (t-s))
  have hg : AnalyticAt ℝ g (x,s) := analyticAt_fst.prod (analyticAt_snd.add analyticAt_const)
  have he : g (x,s) = (x,t) := by simp [g]
  have ha : AnalyticAt ℝ (signed f b ∘ g) (x,s) :=
    (show AnalyticAt ℝ (signed f b) (g (x,s)) by rwa [he]).comp hg
  let k (p : ℂ × ℝ) := (signed f b (g p),s-t)
  have hk : AnalyticAt ℝ k (x,s) := ha.prod analyticAt_const
  have hv : AnalyticAt ℝ (signed f b) (k (x,s)) := by unfold k; rwa [he]
  apply (hv.comp hk).congr
  apply Eventually.of_forall
  intro p
  change signed f b (signed f b (p.1,p.2+(t-s)),s-t) = signed f b p
  rw [add_time hr hf hb,show p.2+(t-s)+(s-t) = p.2 by ring]

theorem propagate (hr : f.Reverses b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hd : f.Solves F) (h₀ : ∀ z, AnalyticAt ℝ (signed f b) (z,0)) : AnalyticFlow f b := by
  intro x T _
  let P (t : ℝ) := AnalyticAt ℝ (signed f b) (x,t)
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have h := (h₀ (signed f b (x,t))).eventually_analyticAt
    have ht : Tendsto (fun u => signed f b (x,u)) (𝓝 t) (𝓝 (signed f b (x,t))) :=
      (Pole.velocity hr.symm hf hb hd t).continuousAt.tendsto
    have h₁ : Tendsto (fun u => u-t) (𝓝 t) (𝓝 0) := by simpa using ((tendsto_id : Tendsto id (𝓝 t) (𝓝 t)).sub_const t)
    have h₂ : Tendsto (fun u => t-u) (𝓝 t) (𝓝 0) := by simpa using ((tendsto_id : Tendsto id (𝓝 t) (𝓝 t)).const_sub t)
    filter_upwards [(ht.prodMk_nhds h₂).eventually h,
      (tendsto_const_nhds.prodMk_nhds h₁).eventually h] with u hu hu'
    exact propext ⟨fun h' => translate hr hf hb h' hu,fun h' => translate hr hf hb h' hu'⟩
  exact (hl.apply_eq_of_preconnectedSpace 0 T).mp (h₀ x)

end Plane.Passage

namespace Plane.Evolution.PolynomialChart
open Plane.Passage

theorem annulus_of_local_flow (d : ℕ) (C : ℕ → ℕ → ℂ) (h : Class d C)
    (h₀ : ∀ z, AnalyticAt ℝ (signed (forward d C) (backward d C)) (z,0))
    (hfin : ((forward d C).Cycle '' {x | (forward d C).IsolatedCycle x}).Finite) :
    (∀ x, x ≠ 0 → (original d C).Returns x) ∨
    (((forward d C).Cycle '' (forward d C).Cycles).Finite ∧
      ∀ x ∈ (forward d C).Cycles, (forward d C).IsolatedCycle x) := by
  have ha := propagate (reverse d C) (complete_forward d C) (complete_backward d C)
    (solves_forward d C) h₀
  have hz : ∀ z, z ≠ 0 → field d C z ≠ 0 :=
    fun z h' => mt (plane_eq_zero_iff _ _ _).mp (h.1 z h')
  exact annulus d C h (analytic_returns ha (regular d C).continuous hz (reverse d C)
    (complete_forward d C) (complete_backward d C) (solves_forward d C)) hfin

end Plane.Evolution.PolynomialChart
