import Plane.InvDisk
import Plane.OscInversion
import Plane.Gaussian
import Plane.ScaleInverse
import Plane.DoubleExp

/-! # Stability under the promise of attraction from every point

The proof works for any positive analytic speed which is a Gaussian
times a function of temperate growth.
-/
noncomputable section
namespace Plane.Escape
open Evolution Filter Function Index Scalar
open scoped ContDiff

def inverted (c : ℂ → ℝ) (M : ℕ) (H : Formula) (e : ℕ) :=
  invField (scaled coords c M H e)

structure Attractive (Y : ℕ → ℂ → ℂ) : Prop where
  regular : ∀ e, ContDiff ℝ ∞ (Y e)
  flat : ∀ e n, iteratedFDeriv ℝ n (Y e) 0 = 0
  analytic : ∀ e w, w ≠ 0 → AnalyticAt ℝ (Y e) w
  lipschitz : ∀ e, ∃ L, LipschitzWith L (Y e)
  dynamics : ∀ e, ∃ g : Evolution ℂ, ODE.Realizes g (Y e) ∧
    g.ForwardComplete ∧ (∀ x, g.Attracted x) ∧
    (∀ x, ‖x‖ ≤ 1 → ∀ t, 0 ≤ t → ‖g.run x t‖ ≤ 1) ∧
    (∀ x, ∀ᶠ t in atTop, ‖g.run x t‖ < 1) ∧
    (¬ Total e → ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, g.Homoclinic x)
  basin : ∀ e x, ODE.Basin (Y e) x
  ls : ∀ e, ODE.LS (Y e) ↔ Total e
  las : ∀ e, ODE.LAS (Y e) ↔ Total e
  gas : ∀ e, ODE.GAS (Y e) ↔ Total e

theorem Attractive.complexity {Y : ℕ → ℂ → ℂ} (h : Attractive Y) :
    Complete PiTwo (fun e => ODE.LS (Y e)) ∧ Complete PiTwo (fun e => ODE.LAS (Y e)) ∧
    Complete PiTwo (fun e => ODE.GAS (Y e)) ∧ ¬ ComputablePred (fun e => ODE.LS (Y e)) := by
  simp only [h.ls,h.las,h.gas]
  exact ⟨total_complete,total_complete,total_complete,total_undecidable⟩


theorem attractive_of_speed {H : Formula} {M : ℕ} (h : EscapeFamily H M)
    {c d : ℂ → ℝ} (hp : ∀ z, 0 < c z) (ha : ∀ z, AnalyticAt ℝ c z)
    (hd : HasTemperateGrowth d) (he : ∀ z, c z = gauss z * d z) :
    Attractive (inverted c M H) := by
  have hz (e : ℕ) : scaled coords c M H e 0 = 0 := by
    simp [scaled,(h.unique_zero e 0).mpr rfl]
  let a (e : ℕ) (z : ℂ) := d z • coords.symm (field M H e (coords z))
  have hg (e : ℕ) : HasTemperateGrowth (a e) := hd.smul (field_temperate h coords e)
  have hs (e : ℕ) : scaled coords c M H e = (fun z => gauss z • a e z) := by
    funext z
    rw [scaled,he,mul_smul]
  have hsm (e : ℕ) : ContDiff ℝ ∞ (inverted c M H e) ∧
      ∀ n, iteratedFDeriv ℝ n (inverted c M H e) 0 = 0 := by
    apply invField_flat
    apply Rapid.smooth
    refine ⟨by simp [invPoint_def,hz],a e,hg e,fun x _ => ?_⟩
    simp only [Function.comp_apply,hs]
  have hl (e : ℕ) : ∃ L, LipschitzWith L (scaled coords c M H e) := by
    rw [hs]
    exact gauss_lip (hg e)
  choose L hL using hl
  choose f b g hf hb iv hr hsol using
    fun e => LocalFlow.inverted_exists_lip (hz e) (hL e)
  have ht (e : ℕ) := inverted_test coords c h
    (continuous_iff_continuousAt.mpr fun z => (ha z).continuousAt) hp (hf e) (hb e) (iv e)
  refine ⟨fun e => (hsm e).1,fun e => (hsm e).2,fun e => pole_analytic h e ha,
    fun e => ⟨_,invField_lipschitz (hL e) (hz e)⟩,fun e => ?_,
    fun e x => ((hr e).basin x).mp ((ht e).1 x),
    fun e => (hr e).ls.symm.trans (ht e).2.1,
    fun e => (hr e).las.symm.trans (ht e).2.2.1,
    fun e => (hr e).gas.symm.trans (ht e).2.2.2.1⟩
  obtain ⟨hin,habs⟩ := invariant h e hp (hsol e) (ht e).1
  exact ⟨_,hr e,(iv e).inverted,(ht e).1,hin,habs,(ht e).2.2.2.2⟩

def brakeSpeed (z : ℂ) := Real.exp (1-Real.exp (‖z‖^2))

theorem inversion_theorem :
    ∃ H M, EscapeFamily H M ∧ Attractive (inverted brakeSpeed M H) := by
  obtain ⟨H,M,h⟩ := escape_theorem
  refine ⟨H,M,h,attractive_of_speed h (fun _ => Real.exp_pos _) ?_
    (double_growth.comp (hasTemperateGrowth_norm_sq ℂ)) ?_⟩
  · intro z
    exact (analyticAt_const.sub (norm_analytic z).rexp).rexp
  · intro z
    simp only [brakeSpeed,Function.comp_apply,gauss,← Real.exp_add]
    congr 1
    ring

end Plane.Escape
