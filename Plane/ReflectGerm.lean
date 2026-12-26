import Plane.ReflectSeriesRow
import Plane.ReflectOracle

/-! # The center criteria at a germ with linear part J -/
noncomputable section
namespace Plane.Focal.Input
open Euler.Net AlgebraicSeries LocalFlow Filter Topology
open Return.Rotation (reflect)
open Exact (algebraicNames)
open scoped ComplexConjugate

def Linear (F : ℂ → ℂ) :=
  HasFDerivAt F (Complex.I • ContinuousLinearMap.id ℝ ℂ) 0

def Admits (g : Isolates.Graph) (e : ℕ) (F : ℂ → ℂ) :=
  F 0 = 0 ∧ Linear F ∧
    ∃ A, Coefficients g e A ∧ Resolve.Expansion A (pointField F)

variable {g : Isolates.Graph} {e : ℕ} {F G : ℂ → ℂ}

theorem model (h : Admits g e F) :
    ∃ X, Return.Rotation.Field X ∧ X =ᶠ[𝓝 0] F := by
  obtain ⟨hz,hd,A,_,he⟩ := h
  have ha := (has_expansion he).analyticAt
  obtain ⟨M⟩ := Sector.model ha hz
  exact ⟨M.F,.of_germ M.lip M.zero (hd.congr_of_eventuallyEq M.eq) (ha.congr M.eq.symm),M.eq⟩

theorem reflect_congr (h : F =ᶠ[𝓝 0] G) : reflect F =ᶠ[𝓝 0] reflect G := by
  have hc : Tendsto (fun z : ℂ => conj z) (𝓝 0) (𝓝 0) := by
    have ht := (show Continuous (fun z : ℂ => conj z) by fun_prop).continuousAt (x := 0)
    simpa using ht.tendsto
  filter_upwards [hc.eventually h] with z hz
  simp only [reflect,hz]

theorem reflect_linear (h : Admits g e F) (he : G =ᶠ[𝓝 0] reflect F) : Linear G := by
  obtain ⟨X,hX,hx⟩ := model h
  exact hX.reflected.linear.congr_of_eventuallyEq (he.trans (reflect_congr hx).symm)

theorem representative (hg : Isolates.Enumerable g) (h : Admits g e F)
    (hx : G =ᶠ[𝓝 0] F) :
    ∃ p, HasFPowerSeriesAt G p 0 ∧
      algebraicNames.Accurate (oracle hg) e (diagonal (fun _ => p)) := by
  obtain ⟨_,_,A,hc,he⟩ := h
  exact ⟨_,(has_expansion he).congr hx.symm,accurate hg hc⟩

theorem criteria (hg : Isolates.Enumerable g) (h : Admits g e F)
    (he : G =ᶠ[𝓝 0] reflect F) :
    (Center F ↔ ODE.LS F ∧ ¬ ODE.LAS F) ∧
    (Center F ↔ ODE.LS F ∧ ODE.LS G) ∧
    (Center F ↔ ¬ ODE.LAS F ∧ ¬ ODE.LAS G) := by
  obtain ⟨X,hX,hx⟩ := model h
  obtain ⟨p,hp,hp'⟩ := representative hg h hx
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp hx
  have hf := stability hX.lip hr (Y := F) (fun _ hz => hu (by simpa using hz))
  have hc := center_eq hX.lip hr (F := F) (fun _ hz => hu (by simpa using hz))
  obtain ⟨s,hs,hv⟩ := Metric.eventually_nhds_iff.mp ((reflect_congr hx).trans he.symm)
  have ht := stability hX.reflected.lip hs (Y := G) (fun _ hz => hv (by simpa using hz))
  have hj := linear_jet (g := fun _ : Unit => X) (p := fun _ => p)
    (fun _ => hp) (fun _ => hX.linear)
  obtain ⟨_,_,q⟩ := all_orders hj hp'.field
  have hcs := q.center_stability (a := ()) (Taylor.of_series hp hX.zero (fun _ _ => rfl)) hX
  have hl := realizes_lip hX.lip hX.zero
  have hb : Center X ↔ Return.Rotation.Center (Return.Rotation.flow hX) := by
    rw [← center_realizes hl]
    exact and_iff_right_of_imp (fun h => hl.ls.mpr (hcs.mp h).1)
  obtain ⟨_,_,_,_,hm,hn,_,hi⟩ := hX.returns
  rw [← hc,hb,← hf.1,← hf.2,← ht.1,← ht.2]
  exact ⟨hcs,hi.symm.trans hm,hi.symm.trans hn⟩

end Plane.Focal.Input
