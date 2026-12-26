import Plane.ApproxGate
import Plane.ApproxExp
import Plane.ApproxActive

/-! # The radial and angular cutoffs have uniform derivative bounds -/
noncomputable section
namespace Plane.Approx
open Euler.Net Filter Topology Patch
open Escape (coords Formula)
open Return.Cutoff (d)

theorem wave_bounds : Bounds (fun _ p => Gate.wave (coords.symm p)) := by
  have hg := (reciprocal.sin weight).pow weight 2
  apply damped hg (fun _ => wave_smooth) (fun _ => wave_flat) (a := 0) zero_le_one
  intro e x hx
  simp only [Gate.wave,ite_eq_right (show coords.symm x ≠ 0 by simpa),
    gate_radius,zero_sub,d]

theorem angular_bounds {U : ℕ → ℕ → Prop} {H : Formula} (h : BandScore U H) :
    Bounds (fun e p => Gate.term (H e) (coords.symm p)) := by
  have hw := gate_weight H
  obtain ⟨k,L,hL,hk⟩ := (gate_T H).disk hw
  obtain ⟨m,Q,hQ,hm⟩ := (gate_q H).disk hw
  obtain ⟨n,A,hA,hn⟩ := (gate_A h).disk hw
  apply cauchy hw (angular_smooth h) (angular_flat h) (k+m+n)
    (fun c => Real.exp (1 - gateScale H c.1 c.2.2))
  · intro c hc
    refine ⟨fun w => cut (L c.1 w) * cut (Q c.1 w) * cut (A c.1 w),?_,Real.exp_pos _,?_⟩
    · filter_upwards [angular_eq h c.1 c.2.2 hc.1] with p hp
      rw [hp,hL,hQ,hA,gate_radius]
      simp [cut,d]
    intro w hb
    obtain ⟨hl,hd,_⟩ := hk c hc w (radius_mono hw hc (by omega : k ≤ k+m+n) hb)
    obtain ⟨hq,he,_⟩ := hm c hc w (radius_mono hw hc (by omega : m ≤ k+m+n) hb)
    obtain ⟨ha,hf,_⟩ := hn c hc w (radius_mono hw hc (by omega : n ≤ k+m+n) hb)
    refine ⟨(hl.cexp.neg.cexp.mul hq.cexp.neg.cexp).mul ha.cexp.neg.cexp,?_⟩
    simp only [cut,norm_mul,Complex.norm_exp,Complex.neg_re,← Real.exp_add,
      Real.exp_le_exp,gateScale]
    have ht : 0 ≤ t c.2.2 := by unfold t; positivity
    linarith [brake_re ht hd,brake_re (sq_nonneg _) he,brake_re (inv_pos.mpr hc.1.2).le hf]
  obtain ⟨B,hB,hb⟩ := decay (k+m+n)
  exact ⟨B,hB,fun c hc n => hb _ _ n _ (hw.nonneg c.1 _ hc.1)⟩

end Plane.Approx
