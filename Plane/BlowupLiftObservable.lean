import Plane.BlowupLiftJet
import Plane.BlowupLiftGraph
import Plane.ResolveArms

/-!
# Analytic observables on a characteristic

Resolve the zero set of the observable along the lifted arc. At a free
marked point it suffices to compare the arc with the unique analytic
graph of zeros. This comparison permits the arc to lie on that graph.
-/
noncomputable section
namespace Plane.BlowupLift
open Filter Set Topology Euler.Net AlgebraicSeries
open Escape (coords)

variable {F : ℂ → ℂ} {z : ℝ → ℂ} {a : ℝ → ℝ} {p : Chart}
  {A : Resolve.Jet} {G H : Pt → Pt} {b : Bool} {m : ℕ}

theorem Arc.canonical (h : Arc F z a) (hd : Directed z) :
    ∃ p : Chart, p.Meets z ∧ (p.swap = true → p.center = 0) := by
  obtain ⟨w,hw,ht⟩ := hd
  obtain ⟨s,hs,hv⟩ : ∃ s : Bool, (orient s w).re ≠ 0 ∧
      (s = true → (orient s w).im = 0) := by
    by_cases he : w.re = 0
    · exact ⟨true,fun h => (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero))
        (Complex.ext he h),fun _ => he⟩
    exact ⟨false,he,by simp⟩
  have hu : Tendsto (fun t => NormedSpace.normalize (orient s (z t))) atTop
      (𝓝 (orient s w)) := by
    simpa only [Function.comp_def,NormedSpace.normalize,orient_smul,norm_orient] using
      (analytic_orient s w).continuousAt.tendsto.comp ht
  obtain ⟨hn,hslope⟩ := slope hu hs
  exact ⟨⟨s,(orient s w).im / (orient s w).re⟩,
    ⟨hn,((h.oriented s).lift hn hslope).limit⟩,fun he => div_eq_zero_iff.mpr (.inl (hv he))⟩

private theorem tendsto_coords (h : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun t => coords (z t)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,map_zero] using (coords.continuous.tendsto 0).comp h

def ZeroDichotomy (G : Pt → Pt) (z : ℝ → ℂ) :=
  (∀ᶠ t in atTop, G (coords (z t)) = 0) ∨ ∀ᶠ t in atTop, G (coords (z t)) ≠ 0

theorem ZeroDichotomy.project (hp : p.Meets z)
    (hf : ∀ᶠ w in 𝓝 (0:Pt), G (BlowupJet.chart p.swap p.center w) = w 0 ^ m • H w)
    (hh : ZeroDichotomy H (p.lift ∘ z)) : ZeroDichotomy G z := by
  have he : ∀ᶠ t in atTop, G (coords (z t)) = 0 ↔ H (coords (p.lift (z t))) = 0 := by
    filter_upwards [(tendsto_coords hp.2).eventually hf,hp.1] with t ht hn
    simp only [Function.comp_apply,← p.coords_project,p.project_lift hn] at ht
    rw [ht,smul_eq_zero]
    exact or_iff_right (pow_ne_zero m hn)
  rcases hh with hh|hh
  · exact .inl ((he.and hh).mono fun _ ht => ht.1.mpr ht.2)
  exact .inr ((he.and hh).mono fun _ ht => mt ht.1.mp ht.2)

theorem Arc.of_finished (h : Arc F z a) (hn : ∀ᶠ t in atTop, (z t).re ≠ 0)
    (hg : Resolve.Expansion A G) (hr : Resolve.Finished A G b) : ZeroDichotomy G z := by
  induction hr generalizing F z a with
  | unit hu =>
    exact .inr ((hg.analytic.continuousAt.tendsto.comp (tendsto_coords h.limit)).eventually_ne hu)
  | @mark A G m ψ hm =>
    have he : ∀ᶠ t in atTop, G (coords (z t)) = 0 ↔ (z t).im - ψ (z t).re = 0 := by
      filter_upwards [(tendsto_coords h.limit).eventually (hm.graph hg)] with t ht
      rw [sub_eq_zero]
      exact ht
    rcases h.graph hn hm.analytic hm.zero with hh|hh|hh
    · exact .inl ((he.and hh).mono fun _ ht => ht.1.mpr ht.2)
    · exact .inr ((he.and hh).mono fun _ ht => mt ht.1.mp ht.2.ne')
    exact .inr ((he.and hh).mono fun _ ht => mt ht.1.mp ht.2.ne)
  | split hz ho H hf hx _ ih =>
    obtain ⟨p,hp,hc⟩ := h.canonical (h.direction hn)
    exact ZeroDichotomy.project hp (hf _ _) (ih p.swap p.center hc (h.transform hp) hp.1 (hx _ _))

theorem Arc.zero_or_nonzero (h : Arc F z a) (hd : Directed z) (hg : Resolve.Expansion A G) :
    ZeroDichotomy G z := by
  by_cases he : A = 0
  · subst A
    left
    filter_upwards [(tendsto_coords h.limit).eventually hg] with t ht
    apply ht.unique
    exact hasSum_zero.congr_fun (fun i => by simp [term])
  obtain ⟨m,ho⟩ := Resolve.order_exists he
  obtain ⟨p,hp⟩ := h.meets hd
  obtain ⟨H,hh,hf⟩ := hg.step ho p.swap p.center
  have hs : Resolve.Finished (Resolve.child A m p.swap p.center) H false := by
    by_contra hd
    exact Resolve.no_bad (t := 0) ⟨hh,ho.newAxis _ _,by simp,hd⟩
  exact ZeroDichotomy.project hp hf ((h.transform hp).of_finished hp.1 hh hs)

theorem Arc.sign_component (h : Arc F z a) (hd : Directed z) (hg : Resolve.Expansion A G)
    (i : Fin 2) : FixedSign (fun t => G (coords (z t)) i) := by
  let H (w : Pt) : Pt := fun _ => G w i
  let B (j : Index) : Pt := fun _ => A j i
  have hh : Resolve.Expansion B H := by
    filter_upwards [hg] with w hw
    apply tendsto_pi_nhds.mpr
    intro k
    have ht : HasSum (fun j => term B w j k) (H w k) := (proj i).hasSum hw
    simpa only [HasSum,Finset.sum_apply] using! ht
  rcases h.zero_or_nonzero hd hh with hp|hp
  · exact .inl (hp.mono fun t ht => congrFun ht 0)
  right
  apply strict
  · filter_upwards [h.cont,(tendsto_coords h.limit).eventually hg.analytic.eventually_continuousAt]
      with t ht hc
    exact (continuous_apply i).continuousAt.comp (f := fun r => G (coords (z r)))
      (hc.comp (f := fun r => coords (z r)) (coords.continuous.continuousAt.comp (f := z) ht))
  filter_upwards [hp] with t ht he
  exact ht (funext fun _ => he)

end Plane.BlowupLift
