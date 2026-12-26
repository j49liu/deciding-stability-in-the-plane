import Plane.ZoomDataCore

/-! # Compact Gevrey estimates for the dilated fields

For fixed e on the punctured unit disk, the uniform weight is
(3 + e) times the pole weight. Absorbing this constant into a power
of the pole weight gives the complex neighborhoods for the Gevrey test.
-/

noncomputable section
namespace Plane.Approx
open Escape (coords)
open Euler.Net

theorem t_coords (z : ℂ) : t (coords z) = (‖z‖^2)⁻¹ := by
  rw [t,coord_re,coord_im,Complex.sq_norm,Complex.normSq_apply,sq,sq]

theorem Tube.pole {f : ℕ → Pt → ℝ} (h : Tube D radial f) (e : ℕ) :
    ∃ a : Pole.Space → ℂ, Pole.Controlled a ∧
      (∀ z, z ≠ 0 → AnalyticAt ℂ a (Pole.embed z)) ∧
      ∀ z, a (Pole.embed z) = (f e (coords z) : ℂ) := by
  obtain ⟨g,he,k,hk⟩ := h
  have hc (z : ℂ) (hz : z ≠ 0) (R : ℕ) (hr : ‖coords z‖ ≤ R) :
      RadiusRule.Control (Pole.embed z) (scale radial (e,R,coords z)) k (g e) :=
    hk (e,R,coords z) ⟨(map_ne_zero_iff coords coords.injective).mpr hz,hr⟩
  refine ⟨g e,?_,?_,fun z => he e (coords z)⟩
  · obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((2+(e:ℝ)+1)^k) (by norm_num : (1:ℝ) < 2)
    refine ⟨m+k,fun z hz => ?_⟩
    have h₀ := hc z hz.1 1 (by simpa using (norm_coords z).trans hz.2.le)
    have hp := Pole.large z hz
    have h1 : 0 < Pole.U z := by linarith
    have he : scale radial (e,1,coords z) = (2+(e:ℝ)+1)*Pole.U z := by
      simp only [scale,radial,Nat.cast_one,t_coords,Pole.U,inv_pow]
    have h2 : scale radial (e,1,coords z)^k ≤ Pole.U z^(m+k) := by
      rw [he,mul_pow,pow_add]
      exact mul_le_mul_of_nonneg_right
        (hm.le.trans (pow_le_pow_left₀ (by norm_num) hp _)) (by positivity)
    refine ⟨h₀.1.trans h2,fun w hw => ?_⟩
    obtain ⟨ha,hb⟩ := h₀.2 w (hw.trans_le (inv_anti₀ (by rw [he]; positivity) h2))
    exact ⟨ha,hb.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))⟩
  · intro z hz
    obtain ⟨R,hR⟩ := exists_nat_gt ‖coords z‖
    have hp := weight.large (e,R,coords z)
      ⟨(map_ne_zero_iff coords coords.injective).mpr hz,hR.le⟩
    have hu : 0 < scale radial (e,R,coords z) := by linarith
    exact ((hc z hz R hR.le).2 _ (by rw [sub_self,norm_zero]; positivity)).1

end Plane.Approx

namespace Plane.Escape.Zoom
open Tame

theorem gevrey {H : Formula} {M d : ℕ} (h : EscapeFamily H M)
    (ha : Attractive (family H M d)) (e : ℕ) : Pole.OnCompact (family H M d e) := by
  obtain ⟨a,ha₀,ha₁,ha₂⟩ := (core_tube h d 0).pole e
  obtain ⟨b,hb₀,hb₁,hb₂⟩ := (core_tube h d 1).pole e
  let C (w : Pole.Space) := a w + b w * Complex.I
  have hc : Pole.Controlled C := Good.add Pole.large ha₀
    (Good.mul Pole.large hb₀ (good_const Pole.large Complex.I))
  let brake (z : ℂ) := Complex.exp (1-Complex.exp z)
  have hd : ∀ z, AnalyticAt ℂ brake z := fun _ =>
    (analyticAt_const.sub analyticAt_id.cexp).cexp
  have he (z : ℂ) (_ : z ≠ 0) :
      family H M d e z = brake (Pole.reciprocal (Pole.embed z)) * C (Pole.embed z) := by
    have hf (j : Fin 2) := family_eq H M d j e (coords z)
    simp only [coords.symm_apply_apply,Approx.t_coords] at hf
    calc
      _ = (coords (family H M d e z) 0 : ℂ) + coords (family H M d e z) 1 * Complex.I :=
        (Complex.re_add_im _).symm
      _ = _ := by
        rw [hf,hf]
        simp only [C,ha₂,hb₂,brake,Pole.reciprocal,Pole.sq_real,Complex.ofReal_mul,
          Complex.ofReal_exp,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv]
        ring
  have hp := (Pole.damped hc he hd (by norm_num : (1:ℝ) ≤ 2)
    (fun _ hv _ hw => Pole.close_bound hv hw) (by simp [family,Evolution.invField])
    (fun _ _ => (ha.regular e).contDiffAt)).2.2
  apply hp.onCompact (g := fun w => brake (Pole.reciprocal w) * C w) he
  exact fun z hz => ((hd _).comp (Pole.analytic_reciprocal hz)).mul
    ((ha₁ z hz).add ((hb₁ z hz).mul analyticAt_const))

end Plane.Escape.Zoom
