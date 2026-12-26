import Plane.MonodromyAngle

/-!
# Angles relative to a moving slit

Use one boundary ray as the cut. All remaining ray angles lie strictly
between −π and π. Their order on a single circle fixes the order at
every positive radius in the disk.
-/
noncomputable section
namespace Plane.Sector
open Slit Monodromy Filter Set Topology Real
open scoped ComplexConjugate

/-- One distinguished arm and the other arms of a punctured disk.
Different arms may have the same limiting direction. -/
structure Fan (ι : Type) (R : ℝ) where
  base : ℝ → ℂ
  arm : ι → ℝ → ℂ
  curve : ContinuousOn base (Ici 0)
  unit : ∀ r, 0 ≤ r → ‖base r‖ = 1
  curves : ∀ i, ContinuousOn (arm i) (Ioo 0 R)
  units : ∀ i r, r ∈ Ioo 0 R → ‖arm i r‖ = 1
  different : ∀ i r, r ∈ Ioo 0 R → arm i r ≠ base r
  distinct : ∀ r ∈ Ioo 0 R, Function.Injective (fun i => arm i r)

namespace Fan
variable {ι : Type} {R r t : ℝ} {v w z : ℂ}

def turn (v : ℂ) (t : ℝ) := Complex.exp (t * Complex.I) * (-v)

theorem norm_turn (hv : ‖v‖ = 1) (t : ℝ) : ‖turn v t‖ = 1 := by
  simp [turn, Complex.norm_exp_ofReal_mul_I, hv]

theorem phase_pt (v w : ℂ) (hr : 0 < r) : phase v (pt w r) = phase v w := by
  rw [phase, phase, pt, mul_assoc, Complex.log_im, Complex.log_im, Complex.arg_real_mul _ hr]

theorem phase_turn (hv : ‖v‖ = 1) (ht : t ∈ Ioo (-π) π) :
    phase v (turn v t) = t := by
  rw [phase, turn, mul_assoc, neg_mul_neg, Complex.mul_conj', hv, Complex.ofReal_one,
    one_pow, mul_one, Complex.log_exp]
  · simp
  · simpa using ht.1
  · simpa using ht.2.le

theorem recover_turn (hv : ‖v‖ = 1) (z : ℂ) : pt (turn v (phase v z)) ‖z‖ = z := by
  have he := Complex.norm_mul_exp_arg_mul_I (z * (-conj v))
  rw [norm_mul, norm_neg, Complex.norm_conj, hv, mul_one] at he
  rw [pt, turn, phase, Complex.log_im, ← mul_assoc, he, mul_assoc, neg_mul_neg,
    mul_comm (conj v), Complex.mul_conj', hv, Complex.ofReal_one, one_pow, mul_one]

theorem phase_on (hv : ‖v‖ = 1) (hz : On v z) : phase v z = π := by
  obtain ⟨r, hr, rfl⟩ := hz
  rw [phase_pt _ _ hr, phase, mul_neg, Complex.mul_conj', hv, Complex.ofReal_one,
    one_pow, Complex.log_im, Complex.arg_neg_one]

theorem phase_mem (hv : ‖v‖ = 1) (hz : z ≠ 0) (hn : ¬ On v z) :
    phase v z ∈ Ioo (-π) π := by
  have hs := slit hv hz hn
  rw [Complex.mem_slitPlane_iff] at hs
  rw [phase, Complex.log_im]
  exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_lt_pi_iff.mpr (hs.imp_left le_of_lt)⟩

theorem phase_eq_on (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : z ≠ 0) :
    phase v z = phase v w ↔ On w z := by
  constructor
  · intro h
    refine ⟨‖z‖, norm_pos_iff.mpr hz, ?_⟩
    rw [← (angle_eq hv hw hz).mp h, pt, Complex.real_smul, Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
  · rintro ⟨r, hr, rfl⟩
    exact phase_pt v w hr

variable (P : Fan ι R)

def angle (i : ι) (r : ℝ) := phase (P.base r) (P.arm i r)
def arg (z : ℂ) := phase (P.base ‖z‖) z

theorem off (i : ι) (hr : r ∈ Ioo 0 R) : ¬ On (P.base r) (P.arm i r) := by
  rintro ⟨s, hs, he⟩
  have hs' : 1 = s := (P.units i r hr).symm.trans
    ((congrArg norm he).trans (norm_pt (P.unit r hr.1.le) hs.le))
  exact P.different i r hr (by simpa [pt, ← hs'] using he)

theorem angle_mem (i : ι) (hr : r ∈ Ioo 0 R) : P.angle i r ∈ Ioo (-π) π :=
  phase_mem (P.unit r hr.1.le) (unit_ne (P.units i r hr)) (P.off i hr)

theorem angle_cont (i : ι) : ContinuousOn (P.angle i) (Ioo 0 R) := by
  intro r hr
  exact Complex.continuous_im.continuousAt.comp_continuousWithinAt
    (((P.curves i r hr).mul ((P.curve.mono (show Ioo 0 R ⊆ Ici (0 : ℝ) from fun _ h => h.1.le) r hr).star.neg)).clog
      (slit (P.unit r hr.1.le) (unit_ne (P.units i r hr)) (P.off i hr)))

theorem angle_inj (hr : r ∈ Ioo 0 R) : Function.Injective (fun i => P.angle i r) := by
  intro i j h
  apply P.distinct r hr
  have he := (angle_eq (P.unit r hr.1.le) (P.units j r hr) (unit_ne (P.units i r hr))).mp h
  simpa [P.units i r hr] using he

theorem ordered {i j : ι} (hr : r ∈ Ioo 0 R) (h : P.angle i r < P.angle j r)
    (ht : t ∈ Ioo 0 R) : P.angle i t < P.angle j t := by
  have hn : i ≠ j := fun he => h.ne (he ▸ rfl)
  have hh : 0 < (P.angle j - P.angle i) t :=
    isPreconnected_Ioo.lt_of_ne ((P.angle_cont j).sub (P.angle_cont i))
      (fun _ hs => sub_ne_zero.mpr ((P.angle_inj hs).ne hn.symm))
      ⟨r, hr, sub_pos.mpr h⟩ ht
  exact sub_pos.mp hh

theorem arg_cont (hz : 0 < ‖z‖) (hn : ¬ On (P.base ‖z‖) z) : ContinuousAt P.arg z := by
  have hc : Continuous (fun y : ℂ => P.base ‖y‖) :=
    P.curve.comp_continuous continuous_norm (fun y => norm_nonneg y)
  exact Complex.continuous_im.continuousAt.comp
    ((continuousAt_id.mul (hc.continuousAt.star.neg)).clog
      (slit (P.unit _ hz.le) (norm_pos_iff.mp hz) hn))

end Fan
end Plane.Sector
