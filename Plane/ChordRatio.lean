import Plane.Chord

/-! # The argument of the quotient of two chords

When z avoids the segment joining A and B, the quotient
(z − B)(B − A)/(z − A) cannot be a real number of the opposite sign
to B − A. Its imaginary part has the sign of the imaginary part of z.
-/
namespace Plane.Transverse
open Set Real

structure Ratio (w z : ℂ) (A B : ℝ) : Prop where
  diff : B ≠ A
  away : z ≠ ↑A
  avoids : z.im = 0 → 0 < (z.re - B)*(z.re - A)
  eq : Complex.exp w * (z - ↑A) = (z - ↑B)*(↑B - ↑A)

namespace Ratio
variable {w z : ℂ} {A B : ℝ} (h : Ratio w z A B)
include h

theorem signs : (0 < sin w.im ↔ 0 < z.im) ∧ (sin w.im < 0 ↔ z.im < 0) := by
  have hq := congrArg Complex.im ((eq_div_iff (sub_ne_zero.mpr h.away)).mpr h.eq)
  rw [Complex.exp_im,Complex.div_im,← sub_div] at hq
  simp only [Complex.mul_im,Complex.sub_im,Complex.ofReal_im,Complex.mul_re,
    Complex.sub_re,Complex.ofReal_re] at hq
  have he : exp w.re * sin w.im = (B-A)^2 * z.im / Complex.normSq (z-↑A) := by
    rw [hq]; ring
  have hd := Complex.normSq_pos.mpr (sub_ne_zero.mpr h.away)
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr h.diff)
  rw [eq_div_iff hd.ne'] at he
  constructor
  · rw [← mul_pos_iff_of_pos_left (exp_pos w.re),← mul_pos_iff_of_pos_right hd,he,
      mul_pos_iff_of_pos_left hp]
  · rw [← mul_lt_mul_iff_right₀ (exp_pos w.re),mul_zero,← mul_lt_mul_iff_left₀ hd,
      zero_mul,he,show (B-A)^2 * z.im < 0 ↔ z.im < 0 by
        simpa using (mul_lt_mul_iff_right₀ hp (b := z.im) (c := 0))]

theorem real_sign (hs : sin w.im = 0) : 0 < cos w.im * (B-A) := by
  have hz : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with a|a|a
    · exact ((h.signs.2.mpr a).ne hs).elim
    · exact a
    · exact ((h.signs.1.mpr a).ne' hs).elim
  have he := congrArg Complex.re h.eq
  simp only [Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.exp_re,
    Complex.sub_im,Complex.ofReal_im,hz,sub_self,mul_zero,sub_zero] at he
  have hh := mul_pos (h.avoids hz) (sq_pos_of_ne_zero (sub_ne_zero.mpr h.diff))
  have hg : 0 < exp w.re * (cos w.im * (B-A)) * (z.re-A)^2 := by
    convert hh using 1
    linear_combination (B-A)*(z.re-A)*he
  exact (mul_pos_iff_of_pos_left (exp_pos _)).mp (pos_of_mul_pos_left hg (sq_nonneg _))

end Ratio
end Plane.Transverse
