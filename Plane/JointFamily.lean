import Plane.JointProduct
import Plane.JointGrowth
import Plane.JointExp
import Plane.Gaussian
import Plane.ScaleInverse

/-! # Local asymptotic stability with two independent indices

The positive change of speed in JointTime allows the use of a single
Gaussian to dominate every derivative. The two arithmetic tests are
therefore realized by smooth, globally Lipschitz planar vector fields.
-/
noncomputable section
namespace Plane.Joint
open Escape Evolution Real Function Index Rates
open scoped ContDiff

variable {U V : ℕ → ℕ → Prop} {H : Formula} {K : ℕ → ℝ → ℝ}

def amplitude (K : ℝ → ℝ) (G : ℂ → ℂ) (z : ℂ) :=
  let s := ‖z‖^2
  exp (-s^2+s) • numerator (K s - 1) (exp (-4*s)) (exp (-8*s)) z (G z)

theorem growth (hh : BandScore U H) (hk : Cross.Data V K) (e j : ℕ) :
    HasTemperateGrowth (amplitude (K j) (aux H e)) := by
  have h := Complex.ofRealCLM.hasTemperateGrowth.comp
    ((cross_growth hk j).sub (.const 1))
  have r := Complex.ofRealCLM.hasTemperateGrowth.comp (exp_growth 4 (by norm_num))
  have t := Complex.ofRealCLM.hasTemperateGrowth.comp (exp_growth 8 (by norm_num))
  have x := (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth
  exact quartic_growth.smul ((h.mul (((h.pow 2).mul (aux_growth hh e)).sub (r.mul x))).add
    ((((r.add (h.pow 2)).mul t).mul (.const Complex.I)).mul x))

theorem rescaled_lip (hh : BandScore U H) (hk : Cross.Data V K) (e j : ℕ) :
    ∃ L, LipschitzWith L (rescaled (K j) (aux H e)) := by
  have he : rescaled (K j) (aux H e) =
      (fun z => gauss z • amplitude (K j) (aux H e) z) := funext (product _ _)
  rw [he]
  exact gauss_lip (growth hh hk e j)

def jointField (H : Formula) (K : ℕ → ℝ → ℝ) (i : ℕ) :=
  invField (rescaled (K i.unpair.2) (aux H i.unpair.1))

theorem smooth (hh : BandScore U H) (hk : Cross.Data V K) (i : ℕ) :
    ContDiff ℝ ∞ (jointField H K i) ∧ (∀ n, iteratedFDeriv ℝ n (jointField H K i) 0 = 0) := by
  apply invField_flat
  apply Rapid.smooth
  refine ⟨by simp [invPoint_def],_,growth hh hk i.unpair.1 i.unpair.2,?_⟩
  exact fun x _ => product _ _ _

theorem joint_theorem :
    ∃ H K, BandScore Shift H ∧ Cross.Classified Universal.U K ∧
      (∀ i, ContDiff ℝ ∞ (jointField H K i) ∧ (∀ n, iteratedFDeriv ℝ n (jointField H K i) 0 = 0)) ∧
      (∀ i, ∃ L, LipschitzWith L (jointField H K i)) ∧
      Complete Difference (fun i => ODE.LAS (jointField H K i)) := by
  obtain ⟨H,hh⟩ := bandScore shifted_enumerable
  obtain ⟨K,hk⟩ := Cross.classified_exists Universal.enumerable
  have hl := rescaled_lip hh hk.toData
  refine ⟨H,K,hh,hk,smooth hh hk.toData,fun i => ?_,rescaled_complete hh hk.toData hl⟩
  obtain ⟨L,hL⟩ := hl i.unpair.1 i.unpair.2
  exact ⟨_,invField_lipschitz hL (rescaled_zero _ _ _)⟩

end Plane.Joint
