import Plane.ApproxBrake
import Plane.ApproxCauchy
import Plane.ApproxPole
import Plane.ApproxGrid
import Plane.ApproxCompile
import Plane.SamplePole

/-! # Effective derivative names for the fields obtained by inversion -/
noncomputable section
namespace Plane.Approx
open Euler.Net Tame Filter Topology Metric
open Escape (coords EscapeFamily Formula inverted brakeSpeed)
open scoped ContDiff

theorem tabulate {f : ℕ → Pt → ℝ} (hb : Bounds f) (ha : ∃ A, Evaluates A f) :
    Uniform f := by
  obtain ⟨A,ha⟩ := ha
  exact uniform hb (compile ha hb)

theorem radius_mono {S : ℕ → Set Pt} {u : ℕ → Pt → ℝ} (h : Weight S u)
    {c : Center} (hc : c ∈ domain S) {k n : ℕ} (hk : k ≤ n) :
    ball (insert c) ((scale u c ^ n)⁻¹) ⊆ ball (insert c) ((scale u c ^ k)⁻¹) := by
  have h1 : 1 ≤ scale u c := by linarith [h.large c hc]
  have h0 : 0 < scale u c := by linarith
  exact ball_subset_ball (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 hk))

theorem damped {f g : ℕ → Pt → ℝ} (hg : Tube D radial g)
    (hs : ∀ e, ContDiff ℝ ∞ (f e)) (hz : ∀ e n, iteratedFDeriv ℝ n (f e) 0 = 0)
    {a : ℝ} (ha : a ≤ 1)
    (he : ∀ e x, x ≠ 0 → f e x = Real.exp (a - Real.exp (t x)) * g e x) : Bounds f := by
  obtain ⟨k,G,hG,hk⟩ := hg.disk weight
  obtain ⟨m,L,hL,hm⟩ := reciprocal.disk weight
  apply cauchy weight hs (fun e p hp => by
    have : p = 0 := by_contra fun h => hp h
    exact this ▸ hz e) (m+k)
    (fun c => 9 * Real.exp (1-t c.2.2) * scale radial c ^ k)
  · intro c hc
    have hu : 0 < scale radial c := by linarith [weight.large c hc]
    refine ⟨fun w => Complex.exp ((a:ℂ) - Complex.exp (L c.1 w)) * G c.1 w,?_,
      by positivity,?_⟩
    · filter_upwards [eventually_ne_nhds (show c.2.2 ≠ 0 from hc.1)] with p hp
      rw [he _ _ hp,hL,hG]
      push_cast
      rfl
    intro w hw
    obtain ⟨hl,hd,_⟩ := hm c hc w (radius_mono weight hc (by omega : m ≤ m+k) hw)
    obtain ⟨hg,_,hb⟩ := hk c hc w (radius_mono weight hc (by omega : k ≤ m+k) hw)
    refine ⟨(analyticAt_const.sub hl.cexp).cexp.mul hg,?_⟩
    rw [norm_mul]
    apply mul_le_mul _ hb (norm_nonneg _) (by positivity)
    apply le_trans _ (brake (weight.nonneg c.1 _ hc.1) hd)
    rw [Complex.norm_exp,Complex.norm_exp,Real.exp_le_exp,Complex.sub_re,
      Complex.sub_re,Complex.ofReal_re,Complex.one_re]
    gcongr
  obtain ⟨B,hB,hb⟩ := brake_bound (m+k) k
  exact ⟨B,hB,fun c hc n => hb _ _ n _ (weight.nonneg c.1 _ hc.1)⟩

theorem pole_uniform {H : Formula} {M : ℕ} (h : EscapeFamily H M) (j : Fin 2) :
    Uniform (fun e p => coords (inverted brakeSpeed M H e (coords.symm p)) j) :=
  tabulate (damped (pole_tube h j) (pole_smooth h j) (pole_flat h j) (a := 1) le_rfl
    (fun e p _ => pole_eq M H j e p)) (Pole.field_evaluates h j)

end Plane.Approx
