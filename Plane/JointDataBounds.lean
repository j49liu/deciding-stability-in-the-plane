import Plane.ApproxDamp
import Plane.JointFamily

/-! # A Gaussian absorbs the polynomial cost of inversion in the joint family -/
noncomputable section
namespace Plane.Approx
open Euler.Net Tame Filter Topology Metric
open scoped ContDiff

theorem gaussian_damped {f g : ℕ → Pt → ℝ} (hg : Tube D radial g)
    (hs : ∀ e, ContDiff ℝ ∞ (f e)) (hz : ∀ e n, iteratedFDeriv ℝ n (f e) 0 = 0)
    (he : ∀ e x, f e x = Real.exp (-(t x)^2) * g e x) : Bounds f := by
  obtain ⟨k,G,hG,hk⟩ := hg.disk weight
  obtain ⟨m,L,hL,hm⟩ := (reciprocal.pow weight 2).disk weight
  apply cauchy weight hs (fun e p hp => by
    have : p = 0 := by_contra fun h => hp h
    exact this ▸ hz e) (m+k)
    (fun c => 9 * Real.exp (1-t c.2.2) * scale radial c ^ k)
  · intro c hc
    have hu : 0 < scale radial c := by linarith [weight.large c hc]
    refine ⟨fun w => Complex.exp (-L c.1 w) * G c.1 w,?_,by positivity,?_⟩
    · filter_upwards with p
      rw [he,hL,hG,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]
    intro w hw
    obtain ⟨hl,hd,_⟩ := hm c hc w (radius_mono weight hc (by omega : m ≤ m+k) hw)
    obtain ⟨hg,_,hb⟩ := hk c hc w (radius_mono weight hc (by omega : k ≤ m+k) hw)
    refine ⟨hl.neg.cexp.mul hg,?_⟩
    rw [norm_mul]
    apply mul_le_mul _ hb (norm_nonneg _) (by positivity)
    rw [Complex.norm_exp,Complex.neg_re]
    apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 9))
    rw [Real.exp_le_exp]
    have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hd)).1
    rw [Complex.sub_re,Complex.ofReal_re] at hh
    nlinarith [sq_nonneg (t c.2.2 - 1/2)]
  obtain ⟨B,hB,hb⟩ := brake_bound (m+k) k
  exact ⟨B,hB,fun c hc n => hb _ _ n _ (weight.nonneg c.1 _ hc.1)⟩

end Plane.Approx
