import Plane.GerkoGermFlow
import Plane.PassageAnnulus

/-!
# Analytic dependence for the reversible evolution

The local existence theorem gives analytic solution germs with a common
time interval. Uniqueness identifies these germs with the signed flow.
Time translation then gives analyticity through every forward time.
-/
noncomputable section
namespace Plane.Passage
open Plane.Transverse Plane.Evolution Set Filter Topology

variable {f b : Evolution ℂ} {F : ℂ → ℂ}

theorem analytic_zero (ha : ∀ z, AnalyticAt ℝ F z)
    (hr : f.Reverses b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hd : f.Solves F) (z : ℂ) : AnalyticAt ℝ (signed f b) (z,0) := by
  let G (p : ℝ × ℂ) := F p.2
  have hG : AnalyticAt ℝ G (0,z) := (ha z).comp analyticAt_snd
  obtain ⟨g,U,hU,δ,hδ,hg⟩ := Dulac.GermFlow.analytic_local hG
  let i (p : ℂ × ℝ) := (((0:ℝ),p.1),p.2)
  have hi : AnalyticAt ℝ i (z,0) :=
    (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
  have h₀ := hg (0,z) (mem_of_mem_nhds hU)
  have hg₀ : AnalyticAt ℝ g (i (z,0)) := (h₀.2 0 ⟨neg_neg_of_pos hδ,hδ⟩).1
  apply (hg₀.comp hi).congr
  let J := Icc (-(δ/2)) (δ/2)
  have hin : J ⊆ Ioo (-δ) δ :=
    Icc_subset_Ioo (by linarith) (by linarith)
  have hZ : (0:ℝ) ∈ Ioo (-(δ/2)) (δ/2) := ⟨by linarith, by linarith⟩
  have hne : ∀ᶠ p in 𝓝 (z,(0:ℝ)), ((0:ℝ),p.1) ∈ U :=
    hi.continuousAt.fst.tendsto.eventually (eventually_mem_set.mpr hU)
  filter_upwards [hne,continuousAt_snd.tendsto.eventually (Icc_mem_nhds hZ.1 hZ.2)] with p hp ht
  have h := hg (0,p.1) hp
  let v (t : ℝ) := g (((0:ℝ),p.1),t)
  let w := splice b f p.1
  have hv : ∀ t ∈ J, HasDerivAt v (F (v t)) t := fun t h' => (h.2 t (hin h')).2
  have hw : ∀ t, HasDerivAt w (F (w t)) t := fun t => Pole.velocity hr.symm hf hb hd t
  have hv' : ContinuousOn v J := fun t h' => (hv t h').continuousAt.continuousWithinAt
  have hw' : ContinuousOn w J := fun t _ => (hw t).continuousAt.continuousWithinAt
  have hl : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr fun x => (ha x).contDiffAt
  have hs := (isCompact_Icc.image_of_continuousOn hv').union
    (isCompact_Icc.image_of_continuousOn hw')
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
    hl.locallyLipschitz.locallyLipschitzOn
  have he : v 0 = w 0 := by
    change g ((0,p.1),0) = splice b f p.1 0
    rw [h.1,splice,ite_eq_left le_rfl,f.start]
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => F)
    (s := fun _ => v '' J ∪ w '' J) (fun _ _ => hK) hZ
    hv' (fun t h' => hv t (Ioo_subset_Icc_self h'))
    (fun t h' => .inl ⟨t,Ioo_subset_Icc_self h',rfl⟩)
    hw' (fun t _ => hw t)
    (fun t h' => .inr ⟨t,Ioo_subset_Icc_self h',rfl⟩) he ht

end Plane.Passage

namespace Plane.Passage
open Plane.Evolution

theorem returns_of_analytic {f b : Evolution ℂ} {F : ℂ → ℂ}
    (ha : ∀ z, AnalyticAt ℝ F z) (hz : ∀ z, z ≠ 0 → F z ≠ 0)
    (hr : f.Reverses b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hd : f.Solves F) : f.AnalyticReturns :=
  analytic_returns (propagate hr hf hb hd (analytic_zero ha hr hf hb hd))
    (continuous_iff_continuousAt.mpr fun z => (ha z).continuousAt) hz hr hf hb hd

end Plane.Passage

namespace Plane.Evolution.PolynomialChart

theorem annulus_of_finite (d : ℕ) (C : ℕ → ℕ → ℂ) (h : Class d C)
    (hfin : ((forward d C).Cycle '' {x | (forward d C).IsolatedCycle x}).Finite) :
    (∀ x, x ≠ 0 → (original d C).Returns x) ∨
    (((forward d C).Cycle '' (forward d C).Cycles).Finite ∧
      ∀ x ∈ (forward d C).Cycles, (forward d C).IsolatedCycle x) :=
  annulus_of_local_flow d C h
    (Passage.analytic_zero (fun z => (binary_charts C d z).1)
      (reverse d C) (complete_forward d C) (complete_backward d C) (solves_forward d C)) hfin

end Plane.Evolution.PolynomialChart
