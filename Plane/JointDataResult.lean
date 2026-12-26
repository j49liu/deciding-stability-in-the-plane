import Plane.JointDataUniform
import Plane.Multiplier
import Plane.ProbeUpper
import Plane.SmoothDataUpper

/-!
# A single smooth presentation realizes the difference-class lower bound

The flow is the canonical maximal flow used by the upper-bound algorithm.
The name of the field also supplies the values and box estimates used by
the search for transverse returns.
-/
noncomputable section
namespace Plane.Probe
open Euler.Net Approx.Data
open Escape (coords)

theorem table_source {D : ℕ → Prop} {F : ℕ → ℂ → ℂ} {s : Fin 2 → Source}
    (h : ∀ e, D e → ∀ j, Good (s j) e (fun p => pointField (F e) p j))
    (hd : ∀ e, D e → ContDiff ℝ 1 (F e)) (hz : ∀ e, D e → F e 0 = 0) :
    Nonempty (Data D F) :=
  ⟨⟨fun e he => (hd e he).locallyLipschitz,hz,oracle s,fun e he =>
    accurate (h e he) (coords.contDiff.comp ((hd e he).comp coords.symm.contDiff))⟩⟩

theorem of_tables {F : ℕ → ℂ → ℂ} (h : ∀ j, Approx.Uniform (fun e p => pointField (F e) p j))
    (hd : ∀ e, ContDiff ℝ 1 (F e)) (hz : ∀ e, F e 0 = 0) :
    Nonempty (Data (fun _ => True) F) := by
  choose s hs using fun j => of_uniform (h j)
  exact table_source (s := s) (fun e _ j => hs j e) (fun e _ => hd e) (fun e _ => hz e)

end Plane.Probe

namespace Plane.Joint
open Euler.Net Rates Index Plane.Cycle
open scoped ContDiff

theorem effective_joint :
    ∃ (F : ℕ → ℂ → ℂ) (s : Probe.Data (fun _ => True) F),
      (∀ j, Approx.Uniform (fun e p => pointField (F e) p j)) ∧
      Complete Difference (fun e => ODE.LAS (F e)) ∧
      ∀ e, ContDiff ℝ ∞ (F e) ∧ (∀ n, iteratedFDeriv ℝ n (F e) 0 = 0) ∧
        (∃ L, LipschitzWith L (F e)) ∧ (∀ z, F e z = 0 ↔ z = 0) ∧
        (s.flow e).ForwardComplete ∧ SmallHyperbolic (s.flow e) (F e) ∧
        ∀ z, z ≠ 0 → (s.flow e).Returns z → Hyperbolic (s.flow e) (F e) z := by
  obtain ⟨H,K,hh,hk,hs,hl,hc⟩ := joint_theorem
  have hz (e : ℕ) : ∀ z, jointField H K e z = 0 ↔ z = 0 := equilibrium hh hk.toData _ _
  have ht := field_uniform hh hk
  obtain ⟨s⟩ := Probe.of_tables (F := jointField H K) ht
    (fun e => (hs e).1.of_le (by simp)) (fun e => (hz e 0).mpr rfl)
  refine ⟨_,s,ht,hc,fun e => ⟨(hs e).1,(hs e).2,hl e,hz e,?_,?_⟩⟩
  · obtain ⟨g,hg,hg',_⟩ := orbit_model hh hk.toData e.unpair.1 e.unpair.2
    intro x t ht
    exact ((s.realizes e trivial).maximal x _ (hg.solve x (hg' x)) t ht).1
  · have hp (z : ℂ) (hne : z ≠ 0) := joint_hyperbolic hh hk
      (i := e) (s.system.solves e trivial) hne
    exact ⟨Multiplier.small hp,hp⟩

end Plane.Joint
