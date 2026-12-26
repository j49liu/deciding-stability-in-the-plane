import Plane.CircuitTracks
import Plane.CircuitLabels
import Plane.CircuitHyperTransition

/-! # The two normalized passage laws in the positive quadrant -/

noncomputable section
namespace Plane.Foliate.Circuit
open Filter Topology Set

variable {α : Type*}

def quadrant (z : ℂ) := 0 < z.re ∧ 0 < z.im

def weakField (f : ℝ × ℝ → ℝ) (z : ℂ) : ℂ := ⟨z.re * f (z.re,z.im),-z.im⟩

def WeakLaw (C : Labels α) :=
  ∀ {f : ℝ × ℝ → ℝ} {L : ℂ → ℝ}, AnalyticAt ℝ f 0 → f 0 = 0 →
    (∀ᶠ x in 𝓝[>] (0:ℝ), 0 < f (x,0)) →
    Tracks (weakField f) quadrant L → Across C L true false false

def HyperLaw (C : Labels α) :=
  ∀ {a : ℂ → ℝ} {L : ℂ → ℝ}, AnalyticAt ℝ a 0 → 0 < a 0 →
    Tracks (Hyper.field a) quadrant L → Across C L true false false

/-- The endpoint law supplies the solutions before their monotonicity
and limiting behavior are established by the local differential equation. -/
def DampedLaw (C : Labels α) :=
  ∀ {f : ℝ × ℝ → ℝ}, AnalyticAt ℝ f 0 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ b c lam : ℝ, b ∈ Ioo 0 ε → c ∈ Ioo 0 ε → 0 < lam →
      ∃ E : ℝ → ℝ, (∀ L : ℝ, 0 < L → ∃ z : ℝ → ℝ, z 0 = b ∧ z 1 = E L ∧
        ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt z (Hyper.damped f c lam L t (z t)) t) ∧
        (StrictMonoOn (fun x => E (Real.log (c/x))) (Ioo 0 c) →
          Tendsto (fun x => E (Real.log (c/x))) (𝓝[>] 0) (𝓝[>] 0) →
          ∀ g : ℝ → ℝ, C.tag (g ∘ (fun x => E (Real.log (c/x)))) = C.tag g)

theorem across_of_comparison {C : Labels α} {L : ℂ → ℝ}
    (h : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ c in 𝓝[>] (0:ℝ), X C L false b = Y C L false c) :
    Across C L true false false := by
  obtain ⟨b,hb⟩ := h.exists
  refine ⟨X C L false b,?_,fun _ => ?_⟩
  · filter_upwards [eventually_nhdsWithin_iff.mp h |>.filter_mono nhdsWithin_le_nhds] with x hx hp
    obtain ⟨c,hc,hc'⟩ := ((hx (by simpa [BlowupJet.sign] using hp)).and hb).exists
    exact hc.trans hc'.symm
  filter_upwards [eventually_nhdsWithin_iff.mp hb |>.filter_mono nhdsWithin_le_nhds] with x hx hp
  exact (hx (by simpa [BlowupJet.sign] using hp)).symm

end Plane.Foliate.Circuit
