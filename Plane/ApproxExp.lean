import Plane.ApproxDamp

/-! # Damping by a single real exponential -/
noncomputable section
namespace Plane.Approx
open Euler.Net Filter Topology
open Escape (coords)
open scoped ContDiff

theorem exp_bounds {f g : ℕ → Pt → ℝ} (hg : Tube D radial g)
    (hs : ∀ e, ContDiff ℝ ∞ (f e)) (hz : ∀ e n, iteratedFDeriv ℝ n (f e) 0 = 0)
    (hle : ∀ e p, g e p ≤ -t p)
    (he : ∀ e x, x ≠ 0 → f e x = Real.exp (g e x)) : Bounds f := by
  obtain ⟨k,G,hG,hk⟩ := hg.disk weight
  apply cauchy weight hs (fun e p hp => by
    have : p = 0 := by_contra fun h => hp h
    exact this ▸ hz e) k (fun c => Real.exp (1 - t c.2.2))
  · intro c hc
    refine ⟨fun w => Complex.exp (G c.1 w),?_,Real.exp_pos _,?_⟩
    · filter_upwards [eventually_ne_nhds (show c.2.2 ≠ 0 from hc.1)] with p hp
      rw [he _ _ hp,hG,Complex.ofReal_exp]
    intro w hw
    obtain ⟨hg,hd,_⟩ := hk c hc w hw
    refine ⟨hg.cexp,?_⟩
    rw [Complex.norm_exp,Real.exp_le_exp]
    have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hd)).2
    rw [Complex.sub_re,Complex.ofReal_re] at hh
    linarith [hle c.1 c.2.2]
  obtain ⟨B,hB,hb⟩ := decay k
  exact ⟨B,hB,fun c hc n => hb _ _ n _ (weight.nonneg c.1 _ hc.1)⟩

theorem pull_flat {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x : Pt)
    (hz : ∀ n, iteratedFDeriv ℝ n f (coords.symm x) = 0) (n : ℕ) :
    iteratedFDeriv ℝ n (fun p => f (coords.symm p)) x = 0 := by
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [show (fun p => f (coords.symm p)) = f ∘ coords.symm.toContinuousLinearMap from rfl,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hf _ hn]
  change (iteratedFDeriv ℝ n f (coords.symm x)).compContinuousLinearMap _ = _
  rw [hz]
  ext
  rfl

end Plane.Approx
