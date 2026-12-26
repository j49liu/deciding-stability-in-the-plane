import Plane.AngularBracket
import Plane.ReturnCycles

/-! # All nonzero periodic orbits of a complete angular flow -/

noncomputable section
namespace Plane.Angular
open Real Set Euler Euler.Net Return
open Escape (coords)
open Spiral (P axis)

abbrev radial (f : Evolution ℂ) := P (pointFlow f)

structure Complete (f : Evolution ℂ) : Prop where
  equation : ∃ F, Spiral.Angular (pointField F) ∧ f.Solves F
  reverse : ∃ b, f.Reverses b
  live : f.ForwardComplete

namespace Complete
variable {f : Evolution ℂ} (h : Complete f)
include h

theorem live_pt : (pointFlow f).ForwardComplete := fun _ t ht => h.live _ t ht

theorem global : Global (radial f) := by
  obtain ⟨F,ha,hf⟩ := h.equation
  obtain ⟨b,hr⟩ := h.reverse
  have ht := point_traces hf
  have hu := point_reverses hr
  refine ⟨fun r hx => ?_,fun x hx y _ he =>
    Spiral.ordered ha ht hu (le_of_lt hx) he (h.live_pt _ _ two_pi_pos.le)
      (h.live_pt _ _ two_pi_pos.le),?_⟩
  · have hz : 0 < ‖axis r‖ := by rw [Spiral.axis_norm (le_of_lt hx)]; exact hx
    exact norm_pos_iff.mpr (hu.nonzero (norm_pos_iff.mp hz) two_pi_pos.le
      (h.live_pt _ _ two_pi_pos.le))
  · have hc : Continuous axis := by
      rw [show axis = fun x : ℝ => coords x from funext fun x => (Spiral.coords_real x).symm]
      fun_prop
    have hq : MapsTo (fun x => (axis x,2*π)) (Ioi 0)
        {p : Pt × ℝ | (pointFlow f).live p.1 p.2} := fun _ _ => h.live_pt _ _ two_pi_pos.le
    have hu := (pointFlow f).continuous.norm.comp
      (hc.prodMk (continuous_const (y := 2*π))).continuousOn hq
    exact hu

theorem next {r : ℝ} (hr : 0 < r) : f.run r (2*π) = (radial f r:ℂ) := by
  obtain ⟨F,ha,hf⟩ := h.equation
  have hu := (Spiral.back ha (point_traces hf) hr.le (h.live_pt _ _ two_pi_pos.le)).1
  rw [← Spiral.coords_real,pointFlow_run,← Spiral.coords_real] at hu
  exact coords.injective hu

theorem iterate {r : ℝ} (hr : 0 < r) (n : ℕ) :
    f.run r (n*(2*π)) = ((radial f)^[n] r:ℂ) := by
  induction n with
  | zero => simp [f.start]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,f.evolve _ _ _ (by positivity) two_pi_pos.le
      (h.live _ _ (by positivity)),ih,h.next (h.global.positive.iterate n hr),
      Function.iterate_succ_apply']

theorem ray_hit {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (he : f.run r t = s) : ∃ n : ℕ, 0 < n ∧ (radial f)^[n] r = s := by
  obtain ⟨F,ha,hf⟩ := h.equation
  have hh := Spiral.from_ray ha (point_traces hf) hr.le ht.le (h.live_pt _ _ ht.le)
  rw [← Spiral.coords_real,pointFlow_run,coords.symm_apply_apply,he,
    Complex.norm_real,Real.norm_of_nonneg hs.le,Cutoff.spin] at hh
  have hex : Complex.exp (t*Complex.I) = 1 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')
    rw [mul_one,← hh]
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hex
  have h₁ : t = (k:ℝ)*(2*π) := by
    apply Complex.ofReal_injective
    push_cast
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hk]
    ring
  have hkp : 0 < k := by
    have : 0 < (k:ℝ) := pos_of_mul_pos_left (h₁ ▸ ht) two_pi_pos.le
    exact_mod_cast this
  have h₂ : t = (k.toNat:ℝ)*(2*π) := by
    rw [h₁,← Int.cast_natCast,Int.toNat_of_nonneg hkp.le]
  rw [h₂,h.iterate hr,Complex.ofReal_inj] at he
  exact ⟨_,by omega,he⟩

theorem ray_returns {r : ℝ} (hr : 0 < r) : f.Returns ↑r ↔ radial f r = r := by
  constructor
  · rintro ⟨t,ht,_,he⟩
    obtain ⟨n,hn,hfix⟩ := h.ray_hit hr hr ht he
    exact (h.global.no_higher_period hn hr).mp hfix
  · intro he
    exact ⟨_,two_pi_pos,h.live _ _ two_pi_pos.le,by rw [h.next hr,he]⟩

theorem bijective :
    BijOn (fun r : ℝ => orbit f ↑r) (Roots (radial f)) {C | Periodic f C} := by
  refine ⟨?_,?_,?_⟩
  · exact fun r hr => ⟨r,Complex.ofReal_ne_zero.mpr hr.1.ne',(h.ray_returns hr.1).mpr hr.2,rfl⟩
  · intro r hr s hs he
    change orbit f r = orbit f s at he
    have hm : (s:ℂ) ∈ orbit f r := by rw [he]; exact orbit_self _ _
    obtain ⟨t,ht,_,h₁⟩ := hm
    rcases ht.eq_or_lt with h₀|ht
    · rw [← h₀,f.start,Complex.ofReal_inj] at h₁
      exact h₁
    obtain ⟨n,_,h₂⟩ := h.ray_hit hr.1 hs.1 ht h₁
    rwa [Function.iterate_fixed hr.2] at h₂
  · rintro C ⟨z,hz,hp,rfl⟩
    obtain ⟨F,ha,hf⟩ := h.equation
    obtain ⟨b,hr⟩ := h.reverse
    obtain ⟨t,ht,he⟩ := Spiral.visit ha (point_traces hf) (h.live_pt (coords z) _ two_pi_pos.le)
    let r := ‖coords (f.run z t)‖
    rw [pointFlow_run,← Spiral.coords_real] at he
    have h₁ : f.run z t = ↑r := coords.injective he
    have hl := h.live z t ht.1
    have h₂ : 0 < r := norm_pos_iff.mpr (map_ne_zero_iff coords coords.injective |>.mpr
      (hr.nonzero hz ht.1 hl))
    have hx : (r:ℂ) ∈ orbit f z := ⟨t,ht.1,hl,h₁⟩
    have hu := orbit_periodic hp hx
    exact ⟨r,⟨h₂,(h.ray_returns h₂).mp hu.1⟩,hu.2⟩

theorem count (k : ℕ) : Many {C | Periodic f C} k ↔ Many (Roots (radial f)) k := by
  constructor
  · rintro ⟨z,hz,hm⟩
    choose r hr hr' using fun i => h.bijective.surjOn (hm i)
    exact ⟨r,fun i j he => hz ((hr' i).symm.trans ((congrArg
      (fun s : ℝ => orbit f s) he).trans (hr' j))),hr⟩
  · rintro ⟨r,hr,hm⟩
    exact ⟨fun i => orbit f (r i),fun i j he => hr (h.bijective.injOn (hm i) (hm j) he),
      fun i => h.bijective.mapsTo (hm i)⟩

end Complete
end Plane.Angular
