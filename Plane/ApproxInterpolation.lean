import Plane.ApproxExp
import Plane.ApproxProfile
import Plane.ApproxSpin
import Plane.SamplePuncture
import Plane.PunctureField

/-! # Derivative bounds for the inverse-square interpolation family -/
noncomputable section
namespace Plane.Puncture
open Euler.Net Approx Interpolation Filter Topology
open Escape (coords)
open scoped ContDiff

variable {R : ℕ → ℕ → Prop} (w : Schedule R)

theorem flat_bounds : Bounds (fun e p => flat w e (‖coords.symm p‖^2)) := by
  have hs (e) : ContDiff ℝ ∞ (fun z : ℂ => flat w e (‖z‖^2)) :=
    (extension_smooth w e).1.comp (contDiff_norm_sq ℝ)
  obtain ⟨C,hC,hg⟩ := profile_growth w
  obtain ⟨k,L,hL,hk⟩ := reciprocal.disk weight
  apply Approx.cauchy weight (fun e => (hs e).comp coords.symm.contDiff) _
    k (fun c => ((C c.1:ℝ)+1) * Real.exp (1 - t c.2.2))
  · intro c hc
    refine ⟨extension w c.1 ∘ L c.1,?_,by positivity,?_⟩
    · filter_upwards [eventually_ne_nhds (show c.2.2 ≠ 0 from hc.1)] with p hp
      have hz : coords.symm p ≠ 0 := by simpa
      have he : ‖coords.symm p‖^2 = p 0 ^ 2 + p 1 ^ 2 := by
        rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]; rfl
      simp only [Function.comp_apply]
      rw [flat_pos w _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)),extends_real,hL,he,t]
    intro z hz
    obtain ⟨ha,hd,_⟩ := hk c hc z hz
    refine ⟨((extends_entire w c.1).differentiableOn.analyticOnNhd isOpen_univ _
      (Set.mem_univ _)).comp ha,?_⟩
    exact (hg c.1 _ (weight.nonneg c.1 _ hc.1) _ hd).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
  · obtain ⟨B,hB,hb⟩ := decay k
    refine ⟨_,Primrec.nat_mul.comp (Primrec.succ.comp (hC.comp .fst)) hB,?_⟩
    intro c hc n
    simp only [Nat.cast_mul,Nat.cast_succ]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb _ _ _ _ (weight.nonneg c.1 _ hc.1)) (by positivity)
  intro e p hp
  have : p = 0 := by_contra fun h => hp h
  subst p
  exact pull_flat (hs e) 0 (by rw [map_zero]; exact radial_flat w e)

theorem field_uniform (j : Fin 2) :
    Uniform (fun e p => coords (Radial.field (flat w e) (coords.symm p)) j) :=
  tabulate ((flat_bounds w).rotate j) (field_evaluates w j)

theorem neg_field_uniform (j : Fin 2) :
    Uniform (fun e p => coords (Radial.field (-flat w e) (coords.symm p)) j) :=
  tabulate ((flat_bounds w).neg.rotate j) (neg_field_evaluates w j)

end Plane.Puncture
