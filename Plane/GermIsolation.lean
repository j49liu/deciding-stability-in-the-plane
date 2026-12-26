import Plane.AlgebraicSeriesGuessBound
import Plane.AlgebraicCharacteristic

/-! # Isolation and the two characteristic cases without a supplied disk -/
noncomputable section
namespace Plane.AlgebraicSeries.Guess
open Euler.Net ChooseRay Filter Topology
open Escape (coords)
open Focal.Exact (algebraicNames)
variable {g : Isolates.Graph} {e : ℕ} {A : Index → Pt} {G : Pt → Pt} {F : ℂ → ℂ}

theorem Untailed.disk_exists (h : Untailed g e A G) :
    ∃ d, Tail A d 1 ∧ ∀ z, ‖z‖ ≤ rad d → HasSum (term A z) (G z) := by
  obtain ⟨n,hn⟩ := h.exists_good
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp h.represents
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hr
  let d := max m (scale n)
  refine ⟨d,fun s ht => le_trans ?_ (hn.tail s ht),fun z hz => hs ?_⟩
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (rad_pos _).le (rad_anti (le_max_right _ _)) _) (norm_nonneg _)
  rw [dist_zero_right]
  exact (hz.trans (rad_anti (le_max_left _ _))).trans_lt hm

theorem Untailed.program (h : Untailed g e A G) :
    Isolates.Program algebraicNames.val g e G (series A) := by
  obtain ⟨d,hd⟩ := h.disk_exists
  have hh : Germ g (fun _ k n => k = d ∧ n = 1) e A G := by
    refine ⟨h.toCoefficients,h.zero,⟨d,1,rfl,rfl⟩,?_⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact hd
  exact hh.program

theorem Untailed.representative (h : Untailed g e A (pointField F)) :
    ∃ X : ℂ → ℂ, LocallyLipschitz X ∧ X 0 = 0 ∧ AnalyticAt ℝ X 0 ∧
      ∃ r > (0:ℝ), ∀ z, ‖z‖ < r → X z = F z := by
  obtain ⟨d,ht,hs⟩ := h.disk_exists
  obtain ⟨M,hM⟩ := h.box 1
  have hb := h.majorant hM ht
  refine ⟨extend F d,?_,?_,?_,_,rad_pos (halfIndex d),fun _ hz => extend_eq hz.le⟩
  · have hp : LocallyLipschitz (pointField (extend F d)) := by
      rw [point_extend]
      exact Series.local_lipschitz fun R => ⟨_,hb.bounds hs h.zero R⟩
    simpa [Function.comp_def] using coords.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
      (hp.comp coords.toContinuousLinearMap.lipschitzWith.locallyLipschitz)
  · rw [extend_eq (by rw [norm_zero]; exact (rad_pos _).le)]
    apply coords.injective
    simpa [pointField] using h.zero
  have ha := hb.analytic hs (z := coords 0) (by simp [rad_pos])
  exact (coords.symm.analyticAt _).comp (ha.comp (coords.analyticAt _))

theorem Untailed.cases (h : Untailed g e A (pointField F)) :
    (¬ Cycle.Isolated F → ¬ ODE.LAS F) ∧
    (Characteristic (-F) → ¬ ODE.LS F) ∧
    (Cycle.Isolated F → Characteristic F → ¬ Characteristic (-F) → ODE.LAS F) := by
  obtain ⟨X,hl,hz,ha,r,hr,he⟩ := h.representative
  obtain ⟨hs,ht⟩ := stability hl hr he
  rw [← hs,← ht]
  have hi : Cycle.Isolated X ↔ Cycle.Isolated F := by
    constructor
    · rintro ⟨d,hd,hx⟩
      refine ⟨min r d,lt_min hr hd,fun z hn hu => ?_⟩
      rw [← he _ (lt_min_iff.mp hu).1]
      exact hx z hn (lt_min_iff.mp hu).2
    rintro ⟨d,hd,hx⟩
    refine ⟨min r d,lt_min hr hd,fun z hn hu => ?_⟩
    rw [he _ (lt_min_iff.mp hu).1]
    exact hx z hn (lt_min_iff.mp hu).2
  have hn (z : ℂ) (hz : ‖z‖ < r) : (-X) z = (-F) z := congrArg Neg.neg (he z hz)
  exact ⟨fun hh => nonisolated hl (mt hi.mp hh),
    fun ho => outgoing hl hz (ho.transfer hr fun z hu => (hn z hu).symm),
    fun hf hc ho => incoming hl hz (hi.mpr hf) ha
      (hc.transfer hr fun z hu => (he z hu).symm) (fun hx => ho (hx.transfer hr hn))⟩

theorem isolation {D : ℕ → Prop} {V : ℕ → ℂ → ℂ} (hg : Isolates.Enumerable g)
    (h : ∀ i, D i → ∃ A, Untailed g i A (pointField (V i))) :
    Upper REPred D (fun i => Cycle.Isolated (V i)) := by
  obtain ⟨B,hB,hb⟩ := Isolates.isolation_exact hg (X := fun i => pointField (V i))
    (D := D) (fun i hi => by obtain ⟨A,hA⟩ := h i hi; exact ⟨_,hA.program⟩)
  refine ⟨B,hB,fun i hi => (hb i hi).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,R,hR,hh⟩
    refine ⟨R,hR,fun z hz hr he => hz (coords.injective ?_)⟩
    rw [map_zero]
    exact hh _ ((norm_coords z).trans_lt hr) (by simp [pointField,he])
  rintro ⟨R,hR,hh⟩
  obtain ⟨A,hA⟩ := h i hi
  exact isolated_coords hA.zero hR hh

end Plane.AlgebraicSeries.Guess
