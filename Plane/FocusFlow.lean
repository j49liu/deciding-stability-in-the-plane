import Plane.FocusDefs
import Plane.CutoffTurn
import Plane.ReturnCycles

/-! # Complete focus flow and its transverse map -/

noncomputable section
namespace Plane.Return.Focus
open Plane.Evolution Filter Topology Set Real
open Plane.Cutoff (spin spin_norm spin_deriv spin_return)

structure Model (R : Bool → ℝ → ℝ) : Prop where
  one : ∀ i x, R i x ≤ 1
  smooth : ContDiff ℝ 1 (coeff R)

namespace Model
variable {R : Bool → ℝ → ℝ} (h : Model R)

def lifted (R : Bool → ℝ → ℝ) (z : ℂ) (p : ℝ × ℝ) :=
  ((1:ℝ),coeff R (spin (exp p.2) p.1 * z))

include h

theorem lifted_global (z : ℂ) :
    ∃ u, u 0 = 0 ∧ ∀ t, HasDerivAt u (coeff R (spin (exp (u t)) t * z)) t := by
  have hcast : ContDiff ℝ 1 Complex.ofReal := Complex.ofRealCLM.contDiff
  have hd := h.smooth
  have hs : ContDiff ℝ 1 (lifted R z) := by unfold lifted spin; fun_prop
  let C := (2:ℝ)
  have hc : 0 ≤ C := by unfold C; positivity
  have hb (p : ℝ × ℝ) : ‖lifted R z p‖ ≤ C := by
    rw [lifted,Prod.norm_def,norm_one,Real.norm_eq_abs]
    exact max_le (by norm_num [C]) (coeff_bound h.one _)
  obtain ⟨γ,hγ,hd⟩ := Radial.bounded_global _ (L := ⟨C,hc⟩) hs.locallyLipschitz hb 0
  have ht (t : ℝ) : HasDerivAt (fun s => (γ s).1-s) 0 t := by
    have hd' : HasDerivAt (fun s => (γ s).1) 1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
    simpa using hd'.fun_sub (hasDerivAt_id' t)
  have he (t : ℝ) : (γ t).1 = t := by
    have hh := is_const_of_deriv_eq_zero (fun t => (ht t).differentiableAt)
      (fun t => (ht t).deriv) t 0
    simpa [hγ,sub_eq_zero] using hh
  refine ⟨fun t => (γ t).2,by simp [hγ],fun t => ?_⟩
  have hu : HasDerivAt (fun t => (γ t).2) (lifted R z (γ t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
  simpa [lifted,he] using hu

theorem complete (z : ℂ) :
    ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => field R) ∧
      ∃ u, (∀ t, X t = spin (exp (u t)) t * z) ∧
        ∀ t, HasDerivAt u (coeff R (X t)) t := by
  obtain ⟨u,hu,hd⟩ := lifted_global h z
  refine ⟨fun t => spin (exp (u t)) t * z,by simp [spin,hu],fun t => ?_,u,fun _ => rfl,hd⟩
  have he := (hd t).exp
  rw [mul_comm] at he
  convert! (spin_deriv he).mul_const z using 1
  simp only [field,mul_assoc]


def flow := LocalFlow.evolution (regular h.smooth) ((sole _ _).mpr rfl)

theorem realizes : ODE.Realizes (flow h) (field R) :=
  LocalFlow.realizes (regular h.smooth) _

theorem live (z : ℂ) (t : ℝ) : (flow h).live z t := by
  obtain ⟨X,hX,hd,_⟩ := complete h z
  exact ⟨X,hX,fun s _ => hd s⟩

theorem formula (z : ℂ) :
    ∃ u : ℝ → ℝ, (∀ t, (flow h).run z t = spin (exp (u t)) t * z) ∧
      (∀ t, ‖(flow h).run z t‖ = exp (u t)*‖z‖) ∧
      ∀ t, HasDerivAt u (coeff R ((flow h).run z t)) t := by
  obtain ⟨X,hX,hd,u,he,hu⟩ := complete h z
  have hm (t : ℝ) : (flow h).run z t = X t :=
    (show LocalFlow.Arc (field R) z t X from ⟨hX,fun s _ => hd s⟩).value
      (regular h.smooth).locallyLipschitz
  refine ⟨u,fun t => (hm t).trans (he t),fun t => ?_,fun t => ?_⟩
  · rw [hm,he,norm_mul,spin_norm (exp_pos _).le]
  · rw [hm]; exact hu t

theorem norm_pos {z : ℂ} (hz : 0 < ‖z‖) (t : ℝ) : 0 < ‖(flow h).run z t‖ := by
  obtain ⟨u,_,he,_⟩ := formula h z
  rw [he]
  exact mul_pos (exp_pos _) hz

theorem norm_rate (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s => ‖(flow h).run z s‖)
      ((‖(flow h).run z t‖ * coeff R ((flow h).run z t))) t := by
  obtain ⟨u,_,he,hu⟩ := formula h z
  convert! (hu t).exp.mul_const ‖z‖ using 1
  · exact funext he
  · rw [he]; ring

theorem injective {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective (fun z => (flow h).run z t) := by
  intro x y he
  let b := LocalFlow.evolution (F := -field R) (regular h.smooth).neg (by simp [field])
  have hr : Reverses (flow h) b := LocalFlow.reverses (regular h.smooth) _
  exact (hr.forward x t ht (live h _ _)).2.symm.trans
    ((congrArg (fun z => b.run z t) he).trans (hr.forward y t ht (live h _ _)).2)

theorem from_axis {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (flow h).run r t = spin ‖(flow h).run r t‖ t := by
  obtain ⟨u,he,hn,_⟩ := formula h r
  rw [hn,he,Complex.norm_real,Real.norm_of_nonneg hr,spin,spin,Complex.ofReal_mul]
  ring

theorem hit_axis (z : ℂ) :
    ∃ t ∈ Icc 0 (2*π), (flow h).run z t = ((‖(flow h).run z t‖:ℝ):ℂ) := by
  obtain ⟨u,he,hn,_⟩ := formula h z
  obtain ⟨t,ht,heq⟩ : ∃ t ∈ Icc 0 (2*π), t+z.arg = 0 ∨ t+z.arg = 2*π := by
    rcases le_total z.arg 0 with ha|ha
    · exact ⟨-z.arg,⟨by linarith,by linarith [Complex.neg_pi_lt_arg z,pi_pos]⟩,
        .inl (by ring)⟩
    · exact ⟨2*π-z.arg,⟨by linarith [Complex.arg_le_pi z,pi_pos],by linarith⟩,.inr (by ring)⟩
  have hex : Complex.exp (t*Complex.I) * Complex.exp (z.arg*Complex.I) = 1 := by
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    rcases heq with heq|heq <;> simp [heq,Complex.exp_two_pi_mul_I]
  refine ⟨t,ht,?_⟩
  rw [hn,he,spin,Complex.ofReal_mul]
  calc
    _ = ((exp (u t):ℂ)*Complex.exp (t*Complex.I)) *
          ((‖z‖:ℂ)*Complex.exp (z.arg*Complex.I)) := by rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by rw [mul_mul_mul_comm,hex,mul_one]

def P (r : ℝ) := ‖(flow h).run r (2*π)‖

theorem P_continuous : Continuous (P h) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  exact ((continuous_at_time (live h (r : ℂ) (2*π))).comp
    Complex.continuous_ofReal.continuousAt).norm

theorem ordered {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) {t : ℝ} (ht : 0 ≤ t) :
    ‖(flow h).run x t‖ < ‖(flow h).run y t‖ := by
  by_contra! hbad
  let D (s : ℝ) := ‖(flow h).run x s‖ - ‖(flow h).run y s‖
  have hd : ContinuousOn D (Icc 0 t) := (continuous_run (live h _ _)).norm.sub
    (continuous_run (live h _ _)).norm
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht hd (show 0 ∈ _ from
    ⟨by simpa [D,(flow h).start,abs_of_nonneg hx,abs_of_pos (hx.trans_lt hy)] using hy.le,
      sub_nonneg.mpr hbad⟩)
  have hu : (x:ℂ) = (y:ℂ) := by
    apply injective h hs.1
    change (flow h).run x s = (flow h).run y s
    rw [from_axis h hx,from_axis h (hx.trans hy.le),sub_eq_zero.mp he]
  exact hy.ne (Complex.ofReal_injective hu)

theorem germ {a : ℝ} (ha : 0 < a) : Return.Germ (P h) a where
  radius := ha
  positive r hr := norm_pos h (by simpa using hr.1.ne') _
  order := fun _ hx _ _ hxy => ordered h hx.1.le hxy two_pi_pos.le
  cont := (P_continuous h).continuousOn

def sectionData {a : ℝ} (ha : 0 < a) :
    Return.Section (flow h) (P h) a where
  germ := germ h ha
  ray := Complex.ofReal
  norm_ray _ hr := by simp [abs_of_pos hr]
  time := fun _ => 2*π
  lower := ⟨_,two_pi_pos,fun _ _ => le_rfl⟩
  hit r hr := ⟨live h _ _,by rw [from_axis h hr.1.le,spin_return]; rfl⟩
  arcs ε he := by
    obtain ⟨δ,hd,hδ⟩ := (flow h).small_for_finite_time (2*π) he
    exact ⟨δ,hd,fun r hr => hδ (r:ℂ) (by simpa [abs_of_pos hr.1] using hr.2)⟩
  first ε he := by
    obtain ⟨δ,hd,hδ⟩ := (flow h).small_for_finite_time (2*π) he
    refine ⟨δ,hd,fun z hz hz' => ?_⟩
    obtain ⟨t,ht,hu⟩ := hit_axis h z
    exact ⟨t,ht.1,fun s hs => hδ z hz' s ⟨hs.1,hs.2.trans ht.2⟩,
      _,⟨norm_pos h hz t,(hδ z hz' t ht).2⟩,hu⟩


end Model
end Plane.Return.Focus
