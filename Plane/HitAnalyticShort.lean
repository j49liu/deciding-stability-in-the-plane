import Plane.GerkoGermFlow
import Plane.FlowDerivative

/-! # Analytic dependence for positive times of a partial evolution

Only the field near the trajectory needs to be analytic. We use uniqueness
to identify the analytical solution germ with the given forward evolution.
-/
noncomputable section
namespace Plane.Hit
open Evolution Set Filter Topology

def trace (f : Evolution ℂ) (p : ℂ × ℝ) := f.run p.1 p.2

variable {f : Evolution ℂ} {F : ℂ → ℂ} {z : ℂ}

theorem short (hd : f.Solves F) (ha : AnalyticAt ℝ F z) :
    ∀ᶠ p in 𝓝 (z,(0:ℝ)), 0 < p.2 → AnalyticAt ℝ (trace f) p := by
  let G (p : ℝ × ℂ) := F p.2
  have hG : AnalyticAt ℝ G (0,z) := ha.comp analyticAt_snd
  obtain ⟨g,U,hU,δ,hδ,hg⟩ := Dulac.GermFlow.analytic_local hG
  let i (p : ℂ × ℝ) := (((0:ℝ),p.1),p.2)
  let A := g ∘ i
  have hi : AnalyticAt ℝ i (z,0) :=
    (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
  have h₀ := hg (0,z) (mem_of_mem_nhds hU)
  have hg₀ : AnalyticAt ℝ g (i (z,0)) := (h₀.2 0 ⟨neg_neg_of_pos hδ,hδ⟩).1
  have hA : AnalyticAt ℝ A (z,0) := hg₀.comp hi
  have hf : ContinuousAt (trace f) (z,0) :=
    f.continuous.continuousAt (f.domain.mem_nhds (f.initial _))
  obtain ⟨K,S,hS,hK⟩ := (show ContDiffAt ℝ 1 F z from ha.contDiffAt).exists_lipschitzOnWith
  have h₁ : ∀ᶠ p in 𝓝 (z,(0:ℝ)), A p ∈ S :=
    hA.continuousAt.preimage_mem_nhds (by rwa [show A (z,0) = z from h₀.1])
  have h₂ : ∀ᶠ p in 𝓝 (z,(0:ℝ)), trace f p ∈ S :=
    hf.preimage_mem_nhds (by rwa [show trace f (z,0) = z from f.start z])
  have h₃ : ∀ᶠ p in 𝓝 (z,(0:ℝ)), f.live p.1 p.2 := f.domain.mem_nhds (f.initial _)
  have h₄ : ∀ᶠ p in 𝓝 (z,(0:ℝ)), ((0:ℝ),p.1) ∈ U :=
    hi.continuousAt.fst.preimage_mem_nhds hU
  have h₅ : ∀ᶠ p in 𝓝 (z,(0:ℝ)), p.2 < δ :=
    continuousAt_snd.tendsto.eventually (gt_mem_nhds hδ)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (h₁.and (h₂.and (h₃.and (h₄.and h₅))))
  have hh : ∀ᶠ p in 𝓝 (z,(0:ℝ)), 0 < p.2 → A p = trace f p := by
    filter_upwards [Metric.ball_mem_nhds (z,(0:ℝ)) hr] with p hp ht
    obtain ⟨_,_,hl,hp',ht'⟩ := h hp
    have hsub (u : ℝ) (hu : u ∈ Icc 0 p.2) : dist (p.1,u) (z,(0:ℝ)) < r := by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht,max_lt_iff] at hp
      rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hu.1,max_lt_iff]
      exact ⟨hp.1,hu.2.trans_lt hp.2⟩
    let v (t : ℝ) := A (p.1,t)
    have hv (u : ℝ) (hu : u ∈ Icc 0 p.2) : HasDerivAt v (F (v u)) u :=
      ((hg _ hp').2 _ ⟨(neg_neg_of_pos hδ).trans_le hu.1,hu.2.trans_lt ht'⟩).2
    have he : v 0 = f.run p.1 0 := (hg _ hp').1.trans (f.start _).symm
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => S)
      (fun _ _ => hK) (fun t hu => (hv t hu).continuousAt.continuousWithinAt)
      (fun t hu => (hv t (Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (fun t hu => (h (hsub t (Ico_subset_Icc_self hu))).1) (continuous_run hl)
      (fun t hu => (hd _ _ hu.1 (live_mono hl (Ico_subset_Icc_self hu))).hasDerivWithinAt)
      (fun t hu => (h (hsub t (Ico_subset_Icc_self hu))).2.1) he (right_mem_Icc.mpr ht.le)
  filter_upwards [hA.eventually_analyticAt,eventually_eventually_nhds.mpr hh]
    with p hp he ht
  exact hp.congr (he.mp ((continuousAt_snd.tendsto.eventually (lt_mem_nhds ht)).mono
    fun _ hu himp => himp hu))

end Plane.Hit
