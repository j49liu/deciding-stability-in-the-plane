import Plane.CrossDataTube
import Plane.ApproxExp

/-! # Effective Cauchy estimates for the crossing amplitudes -/
noncomputable section
namespace Plane.Approx
open Euler.Net Filter Topology
open scoped ContDiff

variable {f : ℕ → Pt → ℝ}

theorem plain_weight : Weight (fun _ => Set.univ) (fun _ _ => 0) :=
  ⟨fun _ _ _ => le_rfl⟩

theorem Tube.bounds (hf : Tube (fun _ => Set.univ) (fun _ _ => 0) f)
    (hs : ∀ e, ContDiff ℝ ∞ (f e)) : Bounds f := by
  obtain ⟨k,G,hG,hk⟩ := hf.disk plain_weight
  apply cauchy plain_weight hs (by simp) k
    (fun c => 9 * Real.exp (1-0) * scale (fun _ _ => 0) c ^ k)
  · intro c hc
    have hu : 0 < scale (fun _ _ => 0) c := by linarith [plain_weight.large c hc]
    refine ⟨G c.1,Eventually.of_forall (fun _ => (hG _ _).symm),by positivity,?_⟩
    intro w hw
    obtain ⟨ha,_,hb⟩ := hk c hc w hw
    exact ⟨ha,hb.trans (le_mul_of_one_le_left (by positivity)
      (by linarith [Real.add_one_le_exp (1-0)]))⟩
  obtain ⟨B,hB,hb⟩ := brake_bound k k
  exact ⟨B,hB,fun c _ n => hb _ _ n 0 le_rfl⟩

private theorem power_exp {z : ℂ} {x : ℝ} {l : ℕ} (hl : l ≠ 0) (hx : 0 ≤ x)
    (hz : ‖z - ((x^l:ℝ):ℂ)‖ ≤ 1/4) :
    ‖Complex.exp (-z)‖ ≤ 9 * Real.exp (1-x) := by
  have hu : x ≤ 1 + x^l := by
    rcases le_total x 1 with h | h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    exact (le_self_pow₀ h hl).trans (le_add_of_nonneg_left zero_le_one)
  have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)).1
  rw [Complex.sub_re,Complex.ofReal_re] at hh
  rw [Complex.norm_exp,Complex.neg_re]
  calc
    _ ≤ Real.exp (1+(1-x)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) (Real.exp_pos _).le

theorem damped_power {l : ℕ} (hn : l ≠ 0) {g : ℕ → Pt → ℝ} (hg : Tube D radial g)
    (hs : ∀ e, ContDiff ℝ ∞ (f e)) (hz : ∀ e n, iteratedFDeriv ℝ n (f e) 0 = 0)
    (he : ∀ e x, x ≠ 0 → f e x = g e x * Real.exp (-(t x)^l)) : Bounds f := by
  obtain ⟨k,G,hG,hk⟩ := hg.disk weight
  obtain ⟨m,L,hL,hm⟩ := (reciprocal.pow weight l).disk weight
  apply cauchy weight hs (fun e p hp => by
    have : p = 0 := by_contra fun h => hp h
    exact this ▸ hz e) (m+k)
    (fun c => 9 * Real.exp (1-t c.2.2) * scale radial c ^ k)
  · intro c hc
    have hu : 0 < scale radial c := by linarith [weight.large c hc]
    refine ⟨fun w => G c.1 w * Complex.exp (-L c.1 w),?_,by positivity,?_⟩
    · filter_upwards [eventually_ne_nhds (show c.2.2 ≠ 0 from hc.1)] with p hp
      rw [he _ _ hp,hL,hG,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]
    intro w hw
    obtain ⟨hl,hd,_⟩ := hm c hc w (radius_mono weight hc (by omega : m ≤ m+k) hw)
    obtain ⟨ha,_,hb⟩ := hk c hc w (radius_mono weight hc (by omega : k ≤ m+k) hw)
    refine ⟨ha.mul hl.neg.cexp,?_⟩
    rw [norm_mul,mul_comm]
    exact mul_le_mul (power_exp hn (weight.nonneg c.1 _ hc.1) hd) hb (norm_nonneg _)
      (by positivity)
  obtain ⟨B,hB,hb⟩ := brake_bound (m+k) k
  exact ⟨B,hB,fun c hc n => hb _ _ n _ (weight.nonneg c.1 _ hc.1)⟩

end Plane.Approx

namespace Plane.Cross
open Euler.Net Approx
open Escape (coords)
open scoped ContDiff

variable {U : ℕ → ℕ → Prop} {H : Height} (h : Classified U H)

theorem sq_radius (p : Pt) : ‖coords.symm p‖^2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]; rfl

include h

theorem outside_bounds : Bounds (fun e p => outside H e (‖coords.symm p‖^2)) := by
  have hs (e : ℕ) : ContDiff ℝ ∞ (outside H e) := by
    have hh : ContDiff ℝ ∞ (H e) := (h.smooth e).of_le le_top
    unfold outside
    fun_prop
  apply Tube.bounds _ (fun e => ((hs e).comp (contDiff_norm_sq ℝ)).comp coords.symm.contDiff)
  have hw := plain_weight
  have hr : Tube (fun _ => Set.univ) (fun _ _ => 0) (fun _ p => ‖coords.symm p‖^2) := by
    simp only [sq_radius]
    exact ((Tube.coord hw 0).pow hw 2).add hw ((Tube.coord hw 1).pow hw 2)
  have hn := (Tube.const hw (-1)).mul hw hr
  have he := hn.exp_nonpos hw (fun _ p _ => by simp)
  have hf := (Tube.const hw 0).regular hw h.formula
  have hi := (hf.sub hw (Tube.const hw 1)).inv hw (by
    refine ⟨0,fun c _ => ?_⟩
    simp only [pow_zero,inv_one]
    apply le_trans _ (le_abs_self _)
    linarith [h.positive c.1 0 (by norm_num)])
  have hu := (hr.regular hw h.formula).sub hw (Tube.const hw 1)
  simpa only [Function.comp_def,outside,div_eq_mul_inv,neg_one_mul] using
    ((Tube.const hw (-1)).mul hw (he.mul hw hi)).mul hw hu

omit h in
theorem flat_radius {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g)
    (hz : ∀ i, iteratedDeriv i g 0 = 0) (n : ℕ) :
    iteratedFDeriv ℝ n (fun z : ℂ => g (‖z‖^2)) 0 = 0 := by
  let f (z : ℂ) := ‖z‖^2
  have hn : ContDiff ℝ ∞ f := contDiff_norm_sq ℝ
  obtain ⟨M,hM⟩ := ((Set.finite_Iic n).image (fun i => ‖iteratedFDeriv ℝ i f 0‖)).bddAbove
  have hj : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hu := norm_iteratedFDeriv_comp_le hs hn hj 0 (C := 0) (D := max M 1)
    (fun i _ => by simp [f,norm_iteratedFDeriv_eq_norm_iteratedDeriv,hz])
    (fun i hi hi' =>
      (show ‖iteratedFDeriv ℝ i f 0‖ ≤ M from hM ⟨i,hi',rfl⟩).trans
        ((le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) (by omega))))
  simpa [Function.comp_def,f] using hu

theorem inside_radial_flat (σ : ℝ) (e n : ℕ) :
    iteratedFDeriv ℝ n (fun z : ℂ => inside H e σ (‖z‖^2)) 0 = 0 :=
  flat_radius (inside_smooth h e σ) (inside_flat h e σ) _

theorem inside_bounds (σ : ℝ) : Bounds (fun e p => inside H e σ (‖coords.symm p‖^2)) := by
  have hg := (Tube.const weight σ).mul weight
    ((reciprocal.regular weight h.formula).sub weight (Tube.const weight 1))
  have hs (e) : ContDiff ℝ ∞ (fun z : ℂ => inside H e σ (‖z‖^2)) :=
    (inside_smooth h e σ).comp (contDiff_norm_sq ℝ)
  apply damped_power (by decide : 4 ≠ 0) hg (fun e => (hs e).comp coords.symm.contDiff)
    (fun e => pull_flat (hs e) 0 (by rw [map_zero]; exact inside_radial_flat h σ e))
  intro e p hp
  have hn : coords.symm p ≠ 0 := by simpa
  rw [Function.comp_apply,inside,damp_eq _ (by positivity),← inv_pow (‖coords.symm p‖^2) 4,sq_radius,t]

end Plane.Cross
