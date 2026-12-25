import Plane.Complete
import Plane.ReturnDouble

/-!
# Interpolation at the inverse squared radius

The scalar argument is the squared radius. We take a zero extension on
the negative half-line. The complex radius is proportional to the square
of the distance from the origin in this scalar variable.
-/

noncomputable section
namespace Plane.Puncture
open Filter Topology Metric Interpolation
open scoped ContDiff
variable {R : ℕ → ℕ → Prop} (w : Schedule R) (e : ℕ)

def flat (s : ℝ) := if 0 < s then profile w e s⁻¹ else 0

theorem flat_pos {s : ℝ} (hs : 0 < s) : flat w e s = profile w e s⁻¹ := ite_eq_left hs

theorem flat_nonpos {s : ℝ} (hs : s ≤ 0) : flat w e s = 0 := ite_eq_right hs.not_gt

theorem local_eq {x : ℝ} (hx : 0 < x) :
    flat w e =ᶠ[𝓝 x] fun s : ℝ => (extension w e (s:ℂ)⁻¹).re := by
  filter_upwards [lt_mem_nhds hx] with s hs
  simpa [flat_pos w e (Set.mem_Ioi.mp hs)] using congrArg Complex.re (extends_real w e s⁻¹)

theorem local_zero {x : ℝ} (hx : x < 0) :
    flat w e =ᶠ[𝓝 x] fun _ => 0 :=
  (eventually_lt_nhds hx).mono fun _ hs => flat_nonpos w e hs.le

theorem analytic_at {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (fun z => extension w e z⁻¹) z :=
  ((extends_entire w e).differentiableOn.analyticOnNhd isOpen_univ _ (Set.mem_univ _)).comp
    (analyticAt_id.inv hz)

theorem regular_away {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ ⊤ (flat w e) x := by
  rcases hx.lt_or_gt with hn|hp
  · exact contDiffAt_const.congr_of_eventuallyEq (local_zero w e hn)
  have he := (smooth w e (n := ⊤)).contDiffAt.comp x
    (contDiffAt_id.inv (show id x ≠ 0 from hx))
  apply he.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hp] with s hs
  exact flat_pos w e hs

def U (x : ℝ) := 1+‖x‖⁻¹
def rad (x : ℝ) := (8*U x^2)⁻¹

theorem u_ge (x : ℝ) : 1 ≤ U x := le_add_of_nonneg_right (by positivity)
theorem u_pos (x : ℝ) : 0 < U x := zero_lt_one.trans_le (u_ge x)
theorem r_pos (x : ℝ) : 0 < rad x := by have := u_pos x; unfold rad; positivity

theorem r_small {x : ℝ} (hx : 0 < x) : rad x ≤ x^2/8 := by
  have he : x^2/8 = (8 * (x⁻¹)^2)⁻¹ := by field_simp
  rw [he,rad]
  apply inv_anti₀ (by positivity)
  have hp : x⁻¹ ≤ U x := by rw [U,Real.norm_eq_abs,abs_of_pos hx]; linarith
  gcongr

theorem disk {x : ℝ} (hx : 0 < x) (hb : x < 1) {z : ℂ}
    (hz : ‖z-(x:ℂ)‖ ≤ rad x) : z ≠ 0 ∧ ‖z⁻¹ - ((U x-1:ℝ):ℂ)‖ ≤ 1/4 := by
  have hd : ‖(x:ℂ)‖ = x := by simp [abs_of_pos hx]
  have hl : x/2 ≤ ‖z‖ := by
    nlinarith [r_small hx,(abs_le.mp (abs_norm_sub_norm_le z (x:ℂ))).1]
  have hn := norm_pos_iff.mp (show 0 < ‖z‖ by linarith)
  have hxx : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have he : ((U x-1:ℝ):ℂ) = (x:ℂ)⁻¹ := by simp [U,Real.norm_eq_abs,abs_of_pos hx]
  have hid : z⁻¹ - (x:ℂ)⁻¹ = (x-z)/(z*(x:ℂ)) := by field_simp
  refine ⟨hn,?_⟩
  rw [he,hid,norm_div,norm_mul,hd,norm_sub_rev,div_le_iff₀ (by positivity)]
  nlinarith [r_small hx]

theorem cauchy {x : ℝ} (hx : 0 < x) (hb : x < 1)
    (hc : ∀ z : ℂ, ‖z - ((U x-1:ℝ):ℂ)‖ ≤ 1/4 →
      ‖extension w e z‖ ≤ Gevrey.damping (1/4) (U x)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (flat w e) x‖ ≤
      8^(n+1) * (n.factorial:ℝ) * U x^(2*n) * Gevrey.damping (1/4) (U x) := by
  have hd : DiffContOnCl ℂ (fun z => extension w e z⁻¹) (ball (x:ℂ) (rad x)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hm := mem_closedBall.mp (closure_ball_subset_closedBall hz)
    rw [dist_eq_norm] at hm
    exact (analytic_at w e (disk hx hb hm).1).differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    n (r_pos x) hd (fun z hz => hc _ (disk hx hb (by
      rw [← dist_eq_norm]; exact (mem_sphere.mp hz).le)).2)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,(local_eq w e hx).iteratedDeriv_eq,
    Punctured.real_derivative (analytic_at w e (by exact_mod_cast hx.ne')),Real.norm_eq_abs]
  refine ((Complex.abs_re_le_norm _).trans h).trans ?_
  rw [rad,inv_pow,div_inv_eq_mul,mul_pow,pow_mul]
  have hu := u_pos x
  have ha : 0 < Gevrey.damping (1/4) (U x) := Real.exp_pos _
  have hh : 0 ≤ 8^n * (n.factorial:ℝ) * (U x^2)^n * Gevrey.damping (1/4) (U x) :=
    by positivity
  rw [pow_succ (8:ℝ) n]
  linarith


theorem extension_smooth :
    ContDiff ℝ ∞ (flat w e) ∧ (∀ n, iteratedFDeriv ℝ n (flat w e) 0 = 0) ∧
    ∀ σ : ℝ, 1 < σ → ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ ∀ n x, ‖x‖ < r →
      ‖iteratedFDeriv ℝ n (flat w e) x‖ ≤ A^(n+1) * (n.factorial : ℝ)^σ := by
  obtain ⟨u,hu,h⟩ := damping w e
  have hp : 0 < u := by linarith
  have hr : 0 < u⁻¹ := by positivity
  have hc (n : ℕ) (x : ℝ) (hb : ‖x‖ < u⁻¹) (hx : x ≠ 0) :
      ‖iteratedFDeriv ℝ n (flat w e) x‖ ≤ 8^(n+1) * (n.factorial:ℝ) * U x^(2*n) *
        Gevrey.damping (1/4) (U x) := by
    rcases hx.lt_or_gt with hn|hn
    · rw [((local_zero w e hn).iteratedFDeriv ℝ n).self_of_nhds,iteratedFDeriv_fun_zero,
        Pi.zero_apply,norm_zero]
      have ha := u_pos x
      exact mul_nonneg (by positivity) (Real.exp_pos _).le
    have he : x < 1 := (show x ≤ ‖x‖ by simp [Real.norm_eq_abs,abs_of_pos hn]).trans_lt (hb.trans_le (inv_le_one_of_one_le₀ hu))
    have hi : u < ‖x‖⁻¹ := (lt_inv_comm₀ hp (norm_pos_iff.mpr hx)).mpr hb
    have hk : u ≤ U x := by unfold U; linarith
    exact cauchy w e hn he (h _ hk) n
  have hb : ∀ᶠ x in 𝓝[≠] (0:ℝ), ‖x‖ < u⁻¹ ∧ x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) hr)] with x hx hx'
    exact ⟨mem_ball_zero_iff.mp hx',hx⟩
  obtain ⟨hs,hf⟩ := Gevrey.smooth_flat (U := U) (flat_nonpos w e le_rfl)
    (fun _ hx => (regular_away w e hx).of_le le_top)
    (.of_forall fun _ => le_add_of_nonneg_left zero_le_one)
    (fun n => ⟨_,1/4,2*n,by norm_num,hb.mono fun x hx => hc n x hx.1 hx.2⟩)
  refine ⟨hs,hf,fun σ hσ => ?_⟩
  obtain ⟨A,ha,he⟩ := Gevrey.all_orders (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (0:ℝ) < 8) hσ 2 0
  refine ⟨A,_,ha,hr,fun n x hx => ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0,hf,norm_zero]
    positivity
  exact (hc _ _ hx hx0).trans (he n _ (u_ge x))

theorem c1 : ContDiff ℝ 1 (flat w e) := (extension_smooth w e).1.of_le (by simp)

end Plane.Puncture
