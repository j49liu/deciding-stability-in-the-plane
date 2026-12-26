import Plane.BlowupLiftObservable
import Plane.BlowupLiftTaylor

/-!
# Nonoscillation of analytic observables

On a planar analytic integral curve tending to zero, existence of a
limiting direction is equivalent to eventual constancy of the sign of
every analytic observable. This applies also to the Lie derivative.
-/
noncomputable section
namespace Plane.BlowupLift
open Euler.Net AlgebraicSeries Filter Set Topology
open Escape (coords)

variable {F : ℂ → ℂ} {z : ℝ → ℂ} {a : ℝ → ℝ} {u : ℂ → ℝ}

theorem Arc.observable (h : Arc F z a) (hd : Directed z) (hu : AnalyticAt ℝ u 0) :
    FixedSign (u ∘ z) := by
  let G (x : Pt) := u (coords.symm x) • (1:Pt)
  have ha : AnalyticAt ℝ G 0 :=
    (hu.comp_of_eq (coords.symm.analyticAt _) (map_zero _)).smul analyticAt_const
  obtain ⟨A,hA⟩ := Taylor.of_analytic ha
  simpa [G,Function.comp_def] using h.sign_component hd hA 0

theorem Arc.direction_iff (h : Arc F z a) :
    Directed z ↔ ∀ u : ℂ → ℝ, AnalyticAt ℝ u 0 → FixedSign (u ∘ z) := by
  refine ⟨fun hd _ hu => h.observable hd hu,fun hu => ?_⟩
  rcases hu _ (Complex.reCLM.analyticAt 0) with hz|hp|hn
  · have hi : ∀ᶠ t in atTop, (orient true (z t)).re ≠ 0 := by
      filter_upwards [hz,h.regular] with t ht hr he
      exact hr.1 (Complex.ext ht he)
    obtain ⟨w,hw,ht⟩ := (h.oriented true).direction hi
    refine ⟨orient true w,(norm_orient _ _).trans hw,?_⟩
    simpa only [Function.comp_def,NormedSpace.normalize,orient_smul,norm_orient,orient_twice]
      using (analytic_orient true w).continuousAt.tendsto.comp ht
  · exact h.direction (hp.mono fun _ ht => ht.ne')
  exact h.direction (hn.mono fun _ ht => ht.ne)

def lie (F : ℂ → ℂ) (u : ℂ → ℝ) (w : ℂ) := fderiv ℝ u w (F w)

theorem Arc.observable_deriv (h : Arc F z a) (hd : Directed z) (hu : AnalyticAt ℝ u 0) :
    (∀ᶠ t in atTop, DifferentiableAt ℝ (u ∘ z) t) ∧ FixedSign (deriv (u ∘ z)) := by
  have ha : AnalyticAt ℝ (lie F u) 0 :=
    ((ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℝ)).analyticAt_bilinear _).comp₂ hu.fderiv h.analytic
  have he : ∀ᶠ t in atTop, HasDerivAt (u ∘ z) (a t * lie F u (z t)) t := by
    filter_upwards [h.regular,h.limit.eventually hu.eventually_analyticAt] with t ht hg
    simpa only [map_smul,smul_eq_mul,lie] using
      hg.differentiableAt.hasFDerivAt.comp_hasDerivAt t ht.2.2.2
  refine ⟨he.mono fun _ ht => ht.differentiableAt,?_⟩
  have hs := strict (u := a) (h.regular.mono fun _ ht => ht.2.2.1)
    (h.regular.mono fun _ ht => ht.2.1)
  rcases h.observable hd ha with hz|hp|hn
  · left
    filter_upwards [he,hz] with t ht hh
    exact ht.deriv.trans (mul_eq_zero_of_right _ hh)
  · right
    rcases hs with hs|hs
    · exact .inl ((he.and (hs.and hp)).mono fun _ hh =>
        hh.1.deriv.symm ▸ mul_pos hh.2.1 hh.2.2)
    exact .inr ((he.and (hs.and hp)).mono fun _ hh =>
      hh.1.deriv.symm ▸ mul_neg_of_neg_of_pos hh.2.1 hh.2.2)
  right
  rcases hs with hs|hs
  · exact .inr ((he.and (hs.and hn)).mono fun _ hh =>
      hh.1.deriv.symm ▸ mul_neg_of_pos_of_neg hh.2.1 hh.2.2)
  exact .inl ((he.and (hs.and hn)).mono fun _ hh =>
    hh.1.deriv.symm ▸ mul_pos_of_neg_of_neg hh.2.1 hh.2.2)

theorem Arc.observable_monotone (h : Arc F z a) (hd : Directed z) (hu : AnalyticAt ℝ u 0) :
    ∃ T : ℝ, (∀ t ≥ T, u (z t) = u 0) ∨ StrictMonoOn (u ∘ z) (Ici T) ∨
      StrictAntiOn (u ∘ z) (Ici T) := by
  obtain ⟨hc,hs⟩ := h.observable_deriv hd hu
  rcases hs with hs|hs|hs
  · obtain ⟨T,hT⟩ := eventually_atTop.mp (hc.and hs)
    have he : ContinuousOn (u ∘ z) (Ici T) := fun t ht =>
      (hT t ht).1.continuousAt.continuousWithinAt
    have hh : DifferentiableOn ℝ (u ∘ z) (interior (Ici T)) := fun t ht =>
      (hT t (interior_subset ht)).1.differentiableWithinAt
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici T) he hh
      (fun t ht => (hT t (interior_subset ht)).2.ge)
    have hn := antitoneOn_of_deriv_nonpos (convex_Ici T) he hh
      (fun t ht => (hT t (interior_subset ht)).2.le)
    have hx (t : ℝ) (ht : T ≤ t) : u (z t) = u (z T) :=
      le_antisymm (hn (mem_Ici.mpr le_rfl) ht ht) (hm (mem_Ici.mpr le_rfl) ht ht)
    have hv : u 0 = u (z T) := tendsto_nhds_unique (hu.continuousAt.tendsto.comp h.limit)
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨T,fun t ht => (hx t ht).symm⟩))
    exact ⟨T,.inl fun t ht => (hx t ht).trans hv.symm⟩
  · obtain ⟨T,hT⟩ := eventually_atTop.mp (hc.and hs)
    exact ⟨T,.inr (.inl (strictMonoOn_of_deriv_pos (convex_Ici T)
      (fun t ht => (hT t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hT t (interior_subset ht)).2)))⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hc.and hs)
  exact ⟨T,.inr (.inr (strictAntiOn_of_deriv_neg (convex_Ici T)
    (fun t ht => (hT t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hT t (interior_subset ht)).2)))⟩

end Plane.BlowupLift
