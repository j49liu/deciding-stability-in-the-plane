import Plane.PoleBounds
import Plane.CauchyCover

/-! # Cauchy and Gevrey estimates for the inverted planar fields -/
noncomputable section
namespace Plane.Pole
open Escape Gevrey Tame Metric Set Filter Topology
open scoped ContDiff

theorem damped {f : ℂ → ℂ} {g : Space → ℂ} {d : ℂ → ℂ} (hg : Controlled g)
    (he : ∀ z, z ≠ 0 → f z = d (reciprocal (embed z)) * g (embed z))
    (hd : ∀ z, AnalyticAt ℂ d z)
    {u : ℝ} (hu : 1 ≤ u)
    (hb : ∀ v : ℝ, u ≤ v → ∀ w : ℂ, ‖w - ((v-1:ℝ):ℂ)‖ ≤ 1/4 →
      ‖d w‖ ≤ Real.exp 1 * damping (1/4) v)
    (h0 : f 0 = 0) (hsm : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z) :
    ContDiff ℝ ∞ f ∧ (∀ n, iteratedFDeriv ℝ n f 0 = 0) ∧ AtPole f := by
  obtain ⟨m,hm⟩ := controlled_disk reciprocal_good
  obtain ⟨k,hk⟩ := controlled_disk hg
  let F (w : Space) := d (reciprocal w) * g w
  have hp : 0 < u := by linarith
  have h (n : ℕ) (x : ℂ) (hx : ‖x‖ < u⁻¹) (hx' : x ≠ 0) :
      ‖iteratedFDeriv ℝ n f x‖ ≤ (2*Real.exp 1)^(n+1) * (n.factorial:ℝ) *
        (U x)^((m+k)*n+k) * damping (1/4) (U x) := by
    have hxD : x ∈ D := ⟨hx',hx.trans_le (inv_le_one_of_one_le₀ hu)⟩
    have hxU := large x hxD
    have h1 : 1 ≤ U x := by linarith
    have hpos : 0 < U x := by linarith
    have hi : u < ‖x‖⁻¹ := (lt_inv_comm₀ hp (norm_pos_iff.mpr hx')).mpr hx
    have hu' : u ≤ U x := by unfold U; nlinarith
    let r := (U x ^ (m+k))⁻¹
    have hs {i : ℕ} (hi : i ≤ m+k) : ball (embed x) r ⊆ ball (embed x) ((U x ^ i)⁻¹) :=
      ball_subset_ball (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 hi))
    have ha : AnalyticOnNhd ℂ F (ball (embed x) r) := fun w hw =>
      ((hd _).comp (hm x hxD w (hs (by omega) hw)).1).mul (hk x hxD w (hs (by omega) hw)).1

    have hb' (w : Space) (hw : w ∈ ball (embed x) r) :
        ‖F w‖ ≤ Real.exp 1 * damping (1/4) (U x) * U x ^ k := by
      have hr := (hm x hxD w (hs (by omega) hw)).2.1
      rw [reciprocal_real] at hr
      unfold F
      rw [norm_mul]
      exact mul_le_mul (hb _ hu' _ hr) (hk x hxD w (hs (by omega) hw)).2.2 (norm_nonneg _)
        (by unfold damping; positivity)
    have eq : f =ᶠ[𝓝 x] F ∘ embed := (eventually_ne_nhds hx').mono fun z hz => he z hz
    rw [(eq.iteratedFDeriv ℝ n).eq_of_nhds]
    have ht := real_bound (w := x) norm_embed (by unfold r; positivity)
      (by unfold damping; positivity) ha hb' n
    refine ht.trans ?_
    unfold r
    rw [div_inv_eq_mul,mul_pow,pow_add (U x) ((m+k)*n),pow_mul,pow_succ (2*Real.exp 1)]
    have hd' : 0 < damping (1/4) (U x) := Real.exp_pos _
    linarith [show 0 ≤ (2*Real.exp 1)^n * (U x ^ (m+k))^n * (n.factorial:ℝ) *
      (Real.exp 1 * damping (1/4) (U x) * U x ^ k) by positivity]
  obtain ⟨hs,hz,hg'⟩ := inverted_pole (f := f) (L := m+k) (d := k) h0 hsm
    (inv_pos.mpr hp) (by norm_num : (0:ℝ) < 1/4) (by positivity : 0 < 2*Real.exp 1) h
  refine ⟨hs,hz,fun σ hσ => ?_⟩
  obtain ⟨A,hA,hA'⟩ := hg' σ hσ
  exact ⟨A,_,hA,inv_pos.mpr hp,hA'⟩

theorem pole_gevrey {H : Formula} {M : ℕ} (h : EscapeFamily H M) (e : ℕ) :
    AtPole (inverted brakeSpeed M H e) := by
  obtain ⟨a,ha,_,ha'⟩ := sine_good (h.formula 0) e
  obtain ⟨b,hb,_,hb'⟩ := sine_good (h.formula 1) e
  have hreg : ∀ z, AnalyticAt ℝ brakeSpeed z := fun z =>
    (analyticAt_const.sub (norm_analytic z).rexp).rexp
  refine (damped (d := fun z => Complex.exp (1-Complex.exp z)) (core_good ha hb)
    (fun z _ => congrFun (restrict (M := M) (H := H) (e := e) ha' hb').symm z)
    (fun z => (analyticAt_const.sub analyticAt_id.cexp).cexp)
    (by norm_num : (1:ℝ) ≤ 2) (fun _ hv _ hw => close_bound hv hw)
    (by simp [inverted]) (fun z hz => (pole_analytic h e hreg z hz).contDiffAt)).2.2

theorem inversion_gevrey {H : Formula} {M : ℕ} (h : EscapeFamily H M) (e : ℕ) :
    OnCompact (inverted brakeSpeed M H e) := by
  obtain ⟨a,_,ha,ha'⟩ := sine_good (h.formula 0) e
  obtain ⟨b,_,hb,hb'⟩ := sine_good (h.formula 1) e
  apply (pole_gevrey h e).onCompact (g := extend a b)
    (fun z _ => congrFun (restrict (M := M) (H := H) (e := e) ha' hb').symm z)
  intro z hz
  exact (analyticAt_const.sub (analytic_reciprocal hz).cexp).cexp.mul
    (analytic_B (ha _ hz) (hb _ hz))

theorem inversion_full :
    ∃ H M, EscapeFamily H M ∧ Attractive (inverted brakeSpeed M H) ∧
      ∀ e, OnCompact (inverted brakeSpeed M H e) := by
  obtain ⟨H,M,h,hs⟩ := inversion_theorem
  exact ⟨H,M,h,hs,inversion_gevrey h⟩

end Plane.Pole
