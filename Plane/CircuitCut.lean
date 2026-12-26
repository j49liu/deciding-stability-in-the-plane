import Plane.CircuitRoot

/-! # A regular base section on the first exceptional divisor -/
noncomputable section
namespace Plane.Foliate.Circuit
open Euler.Net AlgebraicSeries Resolve Filter Topology Set BlowupJet BlowupLift
open Escape (coords)

structure Cut (V : ℂ → ℂ) (c : ℝ) (m : ℕ) (A : Jet) (F : Pt → Pt) : Prop where
  expansion : Expansion A F
  axis : Inv A false
  positive : 0 < A (0,0) 1
  divided : Divided ⟨false,c⟩ m V (complexify F)

def Oriented (V : ℂ → ℂ) := ∃ c m A F, Cut V c m A F

variable {V : ℂ → ℂ} {F : Pt → Pt} {A : Jet} {c : ℝ} {m : ℕ}

private theorem divided_neg (hd : Divided ⟨false,c⟩ m V (complexify F)) :
    Divided ⟨false,c⟩ m (-V) (complexify (-F)) := by
  filter_upwards [hd] with w hw
  have he : complexify (-F) w = -complexify F w :=
    map_neg coords.symm (F (coords w))
  rw [he,smul_neg,← hw]
  apply Complex.ext <;> simp [Chart.adj,BlowupLift.numerator,field,orient]
  ring

theorem orientable (ha : AnalyticAt ℝ V 0) (hz : V 0 = 0) (hm : Monodromic V) :
    Oriented V ∨ Oriented (-V) := by
  obtain ⟨A,hf,hu⟩ := expand ha hz hm
  choose m G hs using steps hf hu
  have hq := quiet (F := pointField V) (by simpa using hm) (by simpa using hz)
    (region false false false)
  obtain ⟨c,hc⟩ := (hs false 0).leading.singular_slopes.1.exists_notMem
  have hi := hq.invariant hf hu hs false c
  have hn : child A false c (m false c) (0,0) ≠ 0 := by
    rw [← ((hs false 0).leading.new_center c).unique (hs false c).leading]
    simpa [child,divide] using hc

  have hp : child A false c (m false c) (0,0) 1 ≠ 0 := by
    intro hh
    apply hn
    funext k
    fin_cases k
    · exact hi 0
    exact hh
  have he := (hs false c).expansion
  have hd := (hs false c).divided
  rw [complexify_point] at hd
  rcases lt_or_gt_of_ne hp with h|h
  · right
    refine ⟨_,_,_,_,he.neg,?_,by simpa using neg_pos.mpr h,divided_neg hd⟩
    intro n
    simp [hi n]
  exact .inl ⟨_,_,_,_,he,hi,h,hd⟩

theorem Cut.near (h : Cut V c m A F) :
    ∀ᶠ w in 𝓝 (0:ℂ), 0 < (complexify F w).im ∧ ContinuousAt (complexify F) w ∧
      Chart.adj ⟨false,c⟩ V w = w.re ^ m • complexify F w := by
  have hp : 0 < (complexify F 0).im := by
    change 0 < F (coords 0) 1
    rw [map_zero,h.expansion.center]
    exact h.positive
  have ha := (named h.expansion).analytic
  have him : ContinuousAt (fun w => (complexify F w).im) 0 :=
    Complex.continuous_im.continuousAt.comp ha.continuousAt
  exact (him.eventually (lt_mem_nhds hp)).and
    ((ha.eventually_analyticAt.mono fun _ hw => hw.continuousAt).and h.divided)

end Plane.Foliate.Circuit
