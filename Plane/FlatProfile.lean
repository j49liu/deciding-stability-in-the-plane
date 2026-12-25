import Plane.SmallDisk
import Plane.ReturnDamping

/-! # Smooth extension from the punctured disk by Cauchy estimates -/
noncomputable section
namespace Plane.Punctured
open Filter Topology Metric Interpolation
open scoped ContDiff
variable {R : ℕ → ℕ → Prop} (w : Schedule R) (e : ℕ)

def analytic (z : ℂ) := extension w e ((z⁻¹)^2)
def flat (s : ℝ) := if s = 0 then 0 else profile w e ((s⁻¹)^2)

theorem local_eq {x : ℝ} (h : x ≠ 0) :
    flat w e =ᶠ[𝓝 x] fun s : ℝ => (analytic w e s).re := by
  filter_upwards [eventually_ne_nhds h] with s hs
  have he := congrArg Complex.re (extends_real w e ((s⁻¹)^2))
  simpa [flat,hs,analytic] using he

theorem analytic_at {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (analytic w e) z :=
  ((extends_entire w e).differentiableOn.analyticOnNhd isOpen_univ _ (Set.mem_univ _)).comp
    ((analyticAt_id.inv hz).pow 2)

theorem regular_away {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (flat w e) x := by
  have he := (smooth w e (n := ∞)).contDiffAt.comp x
    ((contDiffAt_id.inv (show id x ≠ 0 from hx)).pow 2)
  apply he.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with s hs
  simp [flat,hs]

theorem cauchy {x : ℝ} (hx : x ≠ 0) (hb : ‖x‖ < 1)
    (hc : ∀ z : ℂ, ‖z - ((U x-1:ℝ):ℂ)‖ ≤ 1/4 →
      ‖extension w e z‖ ≤ Gevrey.damping (1/4) (U x)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (flat w e) x‖ ≤
      64^(n+1) * (n.factorial:ℝ) * U x^(2*n+0) * Gevrey.damping (1/4) (U x) := by
  have hd : DiffContOnCl ℂ (analytic w e) (ball (x:ℂ) (rad x)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hm := mem_closedBall.mp (closure_ball_subset_closedBall hz)
    rw [dist_eq_norm] at hm
    exact (analytic_at w e (disk hx hb hm).1).differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    n (r_pos x) hd (fun z hz => hc _ (disk hx hb (by
      rw [← dist_eq_norm]; exact (mem_sphere.mp hz).le)).2)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,(local_eq w e hx).iteratedDeriv_eq,
    real_derivative (analytic_at w e (by exact_mod_cast hx)),Real.norm_eq_abs]
  refine ((Complex.abs_re_le_norm _).trans h).trans ?_
  rw [rad,inv_pow,div_inv_eq_mul,mul_pow]
  change _ ≤ 64^(n+1) * (n.factorial:ℝ) * U x^(2*n) * Gevrey.damping (1/4) (U x)
  rw [pow_mul]
  have hu := u_pos x
  have ha : 0 < Gevrey.damping (1/4) (U x) := Real.exp_pos _
  have hh : 0 ≤ 64^n * (n.factorial:ℝ) * (U x^2)^n * Gevrey.damping (1/4) (U x) :=
    by positivity
  rw [pow_succ (64:ℝ) n]
  linarith

theorem extension_smooth :
    ContDiff ℝ ∞ (flat w e) ∧ (∀ n, iteratedFDeriv ℝ n (flat w e) 0 = 0) ∧
    ∀ σ : ℝ, 1 < σ → ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ ∀ n x, ‖x‖ < r →
      ‖iteratedFDeriv ℝ n (flat w e) x‖ ≤ A^(n+1) * (n.factorial : ℝ)^σ := by
  obtain ⟨u,hu,h⟩ := damping w e
  have hp : 0 < u := by linarith
  have hr : 0 < u⁻¹ := by positivity
  have hc (n : ℕ) (x : ℝ) (hb : ‖x‖ < u⁻¹) (hx : x ≠ 0) :
      ‖iteratedFDeriv ℝ n (flat w e) x‖ ≤ 64^(n+1) * (n.factorial:ℝ) * U x^(2*n+0) *
        Gevrey.damping (1/4) (U x) := by
    have he : ‖x‖ < 1 := hb.trans_le (inv_le_one_of_one_le₀ hu)
    have hi : u < ‖x‖⁻¹ := (lt_inv_comm₀ hp (norm_pos_iff.mpr hx)).mpr hb
    have hk : u ≤ U x := by unfold U; nlinarith
    exact cauchy w e hx he (h _ hk) n
  obtain ⟨hs,hf,hg⟩ := Gevrey.inverted_pole (f := flat w e) (L := 2) (d := 0)
    (by simp [flat]) (fun _ hx => regular_away w e hx)
    hr (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 64) hc
  refine ⟨hs,hf,fun σ hσ => ?_⟩
  obtain ⟨A,ha,he⟩ := hg σ hσ
  exact ⟨A,_,ha,hr,he⟩

end Plane.Punctured
