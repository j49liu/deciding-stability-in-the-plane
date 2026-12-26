import Plane.CircuitRay
import Plane.BlowupLiftTaylor
import Plane.FoliateNeg

/-! # Comparison around the first exceptional circle -/
noncomputable section
namespace Plane.Foliate.Circuit
open Euler.Net AlgebraicSeries Resolve Filter Topology Set BlowupJet BlowupLift
open Escape (coords)

variable {X : ℂ → ℂ} {F : Pt → Pt} {A : Jet} {L : ℂ → ℝ}
  {v : ℂ} {c : ℝ} {α : Type*} {C : Labels α}

theorem quiet (hm : Monodromic (complexify F)) (hz : complexify F 0 = 0)
    (P : ℂ → Prop) : Quiet F P := by
  rintro r hr ⟨z,a,hz',hd,ht⟩
  rcases lt_or_gt_of_ne hr with h|h
  · apply hm.2.2
    have he := hz'.scaled (neg_ne_zero.mpr (one_ne_zero : (1:ℝ) ≠ 0))
    rw [neg_one_smul] at he
    apply (characteristic_iff he.analytic (by simp [hz])).mpr
    refine ⟨_,_,he,hd,?_⟩
    filter_upwards [ht] with t h'
    simp only [div_neg,div_one,neg_pos]
    exact neg_of_mul_pos_right h'.1 h.le
  apply hm.2.1
  apply (characteristic_iff hz'.analytic hz).mpr
  exact ⟨_,_,hz',hd,ht.mono fun _ he => pos_of_mul_pos_right he.1 h.le⟩

theorem expand (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hm : Monodromic X) :
    ∃ A, Expansion A (pointField X) ∧ Alone (pointField X) := by
  have hv : AnalyticAt ℝ (pointField X) 0 :=
    (coords.analyticAt _).comp (ha.comp_of_eq (coords.symm.analyticAt _) (map_zero _))
  obtain ⟨A,he⟩ := Taylor.of_analytic hv
  obtain ⟨_,r,hr,hf⟩ := hm.1.point hz
  exact ⟨A,he,Metric.eventually_nhds_iff.mpr ⟨r,hr,fun {z} h => hf z (by simpa using h)⟩⟩

theorem lap (hc : Admissible C) (cor : CornerLaw C)
    (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hm : Monodromic X)
    (hv : Radial v c) (h : Tracks X (slit v) L) (p : Bool → α)
    (hp : ∀ j, ∀ᶠ t in 𝓝[>] (0:ℝ), Circuit.X C (pull L false c) false (sign j*t) = p j) :
    p false = p true := by
  obtain ⟨A,hf,hu⟩ := expand ha hz hm
  choose m G hs using steps hf hu
  have hq := quiet (F := pointField X) (by simpa using hm) (by simpa using hz)
  have h' : Tracks (complexify (pointField X)) (slit v) L := by simpa
  have step (s : Bool) (d : ℝ) (i : Bool)
      (hr : ∀ᶠ w in 𝓝 (0:ℂ), region false i false w → projected s d i (slit v) w) :
      Across C (pull L s d) false i false := by
    have ht := hs s d
    apply compare (regular hc) cor ht.expansion (ht.alone hu)
      ((hq _).step hf ht i hr) (h'.step ht i hr)
      ((hq (region false false false)).invariant hf hu hs s d)
    simp
  exact close (fun i d hd => step _ _ i (hv.free hd)) (fun i => step _ _ i (hv.vert i)) p hp

end Plane.Foliate.Circuit
