import Plane.ApproxDamp
import Plane.FlowChart
import Plane.FlowPeriodic

/-!
# Two charts for the slowed escape field

The overlap is the punctured plane with transition by inversion.
Both charts use forward time. This cancels the reversal in invField.
-/
noncomputable section
namespace Plane.Escape.Globe
open Evolution Function
open scoped ContDiff

def south (H : Formula) (M e : ℕ) := scaled coords brakeSpeed M H e
def north (H : Formula) (M e : ℕ) := -inverted brakeSpeed M H e

variable {H : Formula} {M : ℕ}

theorem transition (H : Formula) (M e : ℕ) {γ : ℝ → ℂ} {t : ℝ}
    (h : HasDerivAt γ (south H M e (γ t)) t) (hn : γ t ≠ 0) :
    HasDerivAt (fun s => invPoint (γ s)) (north H M e (invPoint (γ t))) t := by
  have ht := invPoint_hasDerivAt (X := -south H M e)
    (γ := γ) (t := t) (by simpa using h) hn
  convert ht using 1
  simp only [north,inverted,south,invField,Pi.neg_apply,inner_neg_right]
  module

theorem brake_pos (z : ℂ) : 0 < brakeSpeed z := Real.exp_pos _

theorem brake_analytic (z : ℂ) : AnalyticAt ℝ brakeSpeed z :=
  (analyticAt_const.sub (norm_analytic z).rexp).rexp

theorem brake_continuous : Continuous brakeSpeed :=
  continuous_iff_continuousAt.mpr fun z => (brake_analytic z).continuousAt

theorem south_analytic (h : EscapeFamily H M) (e : ℕ) (z : ℂ) :
    AnalyticAt ℝ (south H M e) z := by
  have hf (p : Pt) : AnalyticAt ℝ (field M H e) p :=
    AnalyticAt.pi (f := fun i x => field M H e x i)
      (fun i => (h.formula i).analytic e _ (Set.mem_univ _))
  exact (brake_analytic z).smul ((coords.symm.analyticAt _).comp
    ((hf _).comp (coords.analyticAt _)))

theorem south_smooth (h : EscapeFamily H M) (e : ℕ) :
    ContDiff ℝ ∞ (south H M e) :=
  contDiff_iff_contDiffAt.mpr fun z => (south_analytic h e z).contDiffAt

theorem south_jacobian (h : EscapeFamily H M) (e : ℕ) :
    HasFDerivAt (south H M e) ((-10:ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hd : HasFDerivAt (field M H e) ((-10:ℝ) • ContinuousLinearMap.id ℝ Pt) (coords 0) :=
    by rw [map_zero]; exact h.derivative e
  have hc := coords.symm.toContinuousLinearMap.hasFDerivAt.comp 0
    (hd.comp 0 coords.toContinuousLinearMap.hasFDerivAt)
  have hp := (brake_analytic 0).differentiableAt.hasFDerivAt.smul hc
  convert! hp using 1
  ext z
  simp [field_origin,brakeSpeed]

theorem south_lip (h : EscapeFamily H M) (e : ℕ) :
    ∃ L, LipschitzWith L (south H M e) := by
  have hg := (double_growth.comp (hasTemperateGrowth_norm_sq ℂ)).smul (field_temperate h coords e)
  obtain ⟨L,hL⟩ := gauss_lip hg
  refine ⟨L,?_⟩
  convert! hL using 1
  funext z
  change brakeSpeed z • coords.symm (field M H e (coords z)) =
    gauss z • (Real.exp (1 - Real.exp (‖z‖^2) + ‖z‖^2) • coords.symm (field M H e (coords z)))
  rw [gauss,smul_smul,brakeSpeed,← Real.exp_add]
  congr 2
  ring

theorem south_zero (h : EscapeFamily H M) (e : ℕ) (z : ℂ) :
    south H M e z = 0 ↔ z = 0 := by
  simp [south,scaled,(brake_pos z).ne',h.unique_zero]

theorem north_zero (h : EscapeFamily H M) (e : ℕ) (z : ℂ) :
    north H M e z = 0 ↔ z = 0 := by
  by_cases hz : z = 0
  · simp [hz,north,inverted]
  change - invField (south H M e) z = 0 ↔ _
  rw [neg_eq_zero,PolynomialChart.invField_eq_zero_iff hz,south_zero h,invPoint_zero_iff]

theorem north_regular (h : EscapeFamily H M) (e : ℕ) :
    ContDiff ℝ ∞ (north H M e) ∧ (∀ n, iteratedFDeriv ℝ n (north H M e) 0 = 0) ∧
    (∀ z, z ≠ 0 → AnalyticAt ℝ (north H M e) z) ∧ Pole.OnCompact (north H M e) := by
  have ha : Attractive (inverted brakeSpeed M H) :=
    attractive_of_speed h brake_pos brake_analytic
      (double_growth.comp (hasTemperateGrowth_norm_sq ℂ)) (fun z => by
        simp only [brakeSpeed,Function.comp_apply,gauss,← Real.exp_add]
        congr 1
        ring)
  exact ⟨(ha.regular e).neg,fun n => by simp [north,iteratedFDeriv_neg,ha.flat],
    fun z hz => (ha.analytic e z hz).neg,(Pole.inversion_gevrey h e).neg⟩

end Plane.Escape.Globe
