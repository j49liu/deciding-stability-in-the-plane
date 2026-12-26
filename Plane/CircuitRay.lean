import Plane.CircuitCircle
import Plane.CircuitSlit
import Plane.CircuitRegular

/-! # Projecting the cut to the original plane -/
noncomputable section
namespace Plane.Foliate.Circuit
open Euler.Net AlgebraicSeries Resolve Filter Topology Set BlowupJet BlowupLift Monodromy Slit

structure Radial (v : ℂ) (c : ℝ) : Prop where
  unit : ‖v‖ = 1
  pos : 0 < v.re
  slope : v.im = v.re*c

variable {v : ℂ} {c d : ℝ} {i : Bool}

theorem direction (c : ℝ) : ∃ v, Radial v c := by
  let u : ℂ := ⟨1,c⟩
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr (fun h => one_ne_zero (congrArg Complex.re h))
  exact ⟨‖u‖⁻¹ • u,by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,
    inv_mul_cancel₀ hn.ne'],by simpa [u] using inv_pos.mpr hn,by simp [u]⟩

theorem Radial.coord (h : Radial v c) (x : ℝ) :
    pt v x = ⟨x*v.re,x*v.re*c⟩ := by
  apply Complex.ext <;> simp [Slit.pt,h.slope,mul_assoc]

theorem Radial.on (h : Radial v c) {z : ℂ} (hz : On v z) :
    0 < z.re ∧ z.im = z.re*c := by
  obtain ⟨r,hr,rfl⟩ := hz
  rw [h.coord]
  exact ⟨mul_pos hr h.pos,rfl⟩

theorem Radial.outside (h : Radial v c) {w : ℂ} (hx : w.re ≠ 0)
    (hy : w.re > 0 → w.im+d ≠ c) : slit v (Chart.project ⟨false,d⟩ w) := by
  refine ⟨fun he => hx (congrArg Complex.re he),fun he => ?_⟩
  obtain ⟨hp,hl⟩ := h.on he
  exact hy hp (mul_left_cancel₀ hx hl)

theorem Radial.free (h : Radial v c) (hd : i = false → d ≠ c) :
    ∀ᶠ w in 𝓝 (0:ℂ), region false i false w → projected false d i (slit v) w := by
  have hn : ∀ᶠ w in 𝓝 (0:ℂ), i = false → w.im + d ≠ c := by
    cases i
    · have hu : ContinuousAt (fun w : ℂ => w.im+d) 0 := by fun_prop
      exact (hu.eventually_ne (by simpa using hd rfl : (0:ℂ).im+d ≠ c)).mono fun _ h _ => h
    simp
  filter_upwards [hn] with w hw hp
  refine ⟨hp.1,h.outside (right_ne_zero_of_mul hp.1.ne') (fun ht => hw ?_)⟩
  cases i
  · rfl
  have := hp.1
  simp [sign,ht.not_gt] at this

theorem Radial.vert (h : Radial v c) (i : Bool) :
    ∀ᶠ w in 𝓝 (0:ℂ), region false i false w → projected true 0 i (slit v) w := by
  have hu : ContinuousAt (fun w : ℂ => (w.im+0)*c) 0 := by fun_prop
  filter_upwards [hu.eventually_ne (by simp : ((0:ℂ).im+0)*c ≠ 1)] with w hw hp
  have hn := right_ne_zero_of_mul hp.1.ne'
  refine ⟨hp.1,fun he => hn (congrArg Complex.im he),fun he => ?_⟩
  have hx : w.re = w.re * (w.im+0)*c := (h.on he).2
  rw [mul_assoc] at hx
  exact hw (mul_left_cancel₀ hn (hx.symm.trans (mul_one _).symm))

end Plane.Foliate.Circuit
