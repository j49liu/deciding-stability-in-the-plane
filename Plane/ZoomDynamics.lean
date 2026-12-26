import Plane.ZoomDisk
import Plane.ZoomLipschitz
import Plane.ZoomRaw

/-! # Dynamics of the uniformly Lipschitz inverted family -/
noncomputable section
namespace Plane.Escape.Zoom
open Evolution Filter Topology Set Function
open scoped ContDiff
variable {H : Formula} {M : ℕ}

theorem analytic (h : EscapeFamily H M) (d e : ℕ) (w : ℂ) (hw : w ≠ 0) :
    AnalyticAt ℝ (family H M d e) w := by
  have hv : AnalyticAt ℝ invPoint w := by
    rw [show (invPoint : ℂ → ℂ) = fun z => (‖z‖^2)⁻¹ • z from funext invPoint_def]
    exact ((norm_analytic w).inv (by positivity)).smul analyticAt_id
  have hF (p : Pt) : AnalyticAt ℝ (field M H e) p :=
    AnalyticAt.pi (f := fun i x => field M H e x i)
      (fun i => (h.formula i).analytic e _ (mem_univ _))
  have hs : AnalyticAt ℝ (fun y => source H M d e (invPoint y)) w :=
    ((speed_analytic M _).comp hv).smul (((chart d e).symm.analyticAt _).comp
      ((hF _).comp (((chart d e).analyticAt _).comp hv)))
  let A : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  have hmul : AnalyticAt ℝ
      (fun y => 2 * inner ℝ y (source H M d e (invPoint y))) w :=
    analyticAt_const.mul ((A.analyticAt_bilinear _).comp₂ analyticAt_id hs)
  exact (hmul.smul analyticAt_id).sub ((norm_analytic w).smul hs)

theorem flat (h : EscapeFamily H M) (d e : ℕ) :
    ContDiff ℝ ∞ (family H M d e) ∧ ∀ n, iteratedFDeriv ℝ n (family H M d e) 0 = 0 := by
  let a (z : ℂ) := (2:ℝ)^M • (Real.exp (1 - Real.exp (‖z‖^2) + ‖z‖^2) • raw H M d e z)
  have hg : HasTemperateGrowth a :=
    (HasTemperateGrowth.const ((2:ℝ)^M)).smul
      ((double_growth.comp (hasTemperateGrowth_norm_sq ℂ)).smul (field_temperate h (chart d e) e))
  apply invField_flat
  apply Rapid.smooth
  refine ⟨by simp [invPoint_def,source_zero h],a,hg,fun x _ => ?_⟩
  change source H M d e (invPoint x) = _
  rw [source_eq]
  unfold a
  rw [smul_comm (gauss _),smul_smul (gauss _),gauss,brakeSpeed,← Real.exp_add]
  congr 3
  ring

theorem attractive (h : EscapeFamily H M) {d : ℕ} {L : NNReal}
    (hL : ∀ e, LipschitzWith L (source H M d e)) : Attractive (family H M d) := by
  have hp (z : ℂ) : 0 < speed M z := mul_pos (by positivity) (Real.exp_pos _)
  have hc : Continuous (speed M) := continuous_iff_continuousAt.mpr fun z =>
    (speed_analytic M z).continuousAt
  choose f b g hf hb iv hr hsol using
    fun e => LocalFlow.inverted_exists_lip (source_zero h d e) (hL e)
  have ht (e : ℕ) := inverted_test (chart d e) (speed M) h hc hp (hf e) (hb e) (iv e)
  refine ⟨fun e => (flat h d e).1,fun e => (flat h d e).2,analytic h d,
    fun e => ⟨_,invField_lipschitz (hL e) (source_zero h d e)⟩,fun e => ?_,
    fun e x => ((hr e).basin x).mp ((ht e).1 x),
    fun e => (hr e).ls.symm.trans (ht e).2.1,
    fun e => (hr e).las.symm.trans (ht e).2.2.1,
    fun e => (hr e).gas.symm.trans (ht e).2.2.2.1⟩
  have he := reverse_escape (chart d e) (speed M) h hp (hb e) (iv e).backward
  obtain ⟨hin,habs⟩ := (iv e).unit_disk he (hsol e) (Real.exp_pos _) (source_disk h d e)
  exact ⟨_,hr e,(iv e).inverted,(ht e).1,hin,habs,(ht e).2.2.2.2⟩

theorem common (h : EscapeFamily H M) :
    ∃ (d : ℕ) (L : NNReal), Attractive (family H M d) ∧
      ∀ e, LipschitzWith L (family H M d e) := by
  obtain ⟨d,_,_,hc,hb⟩ := raw_bound h
  obtain ⟨L,hL⟩ := uniform_lip h hc hb
  exact ⟨d,9*L,attractive h hL,fun e => invField_lipschitz (hL e) (source_zero h d e)⟩

end Plane.Escape.Zoom
