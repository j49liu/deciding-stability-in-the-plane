import Plane.ScoreSigns

/-! # The boundaries of the escape strip in the positive quadrant -/
noncomputable section
namespace Plane.Escape
open Real

def Strip (n : ℕ) (x y : ℝ) : Prop :=
  16 ≤ x ∧ 1 ≤ 8*x*(y-π*n) ∧ y-π*n ≤ 1/64

variable {H : Formula} {U : ℕ → ℕ → Prop} {e n : ℕ} {x y h : ℝ}

theorem Strip.height (hs : Strip n x y) (hn : 1 ≤ n) : 3 < y := by
  have hx : 0 < 8*x := by linarith [hs.1]
  have hy : 0 < y - π*n :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hs.2.1) hx.le
  have ht : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [pi_gt_three,le_mul_of_one_le_right pi_pos.le ht]

theorem Strip.in_band (hs : Strip n x y) (hn : 1 ≤ n) :
    |abs y - π * n| ≤ 1/64 := by
  have hx : 0 < 8*x := by linarith [hs.1]
  have hy : 0 < y - π*n :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hs.2.1) hx.le
  rw [abs_of_pos (show 0 < y by linarith [hs.height hn]),abs_of_pos hy]
  exact hs.2.2

theorem sin_band (n : ℕ) (y : ℝ) : sin y ^ 2 ≤ (y - π*n)^2 := by
  have h := abs_sin_sub_sin_le y (π*n)
  rw [mul_comm π, sin_nat_mul_pi, sub_zero, mul_comm (n : ℝ)] at h
  exact sq_le_sq.mpr h

theorem A_lower (hh : 1 < h) (hy : 3 < y) (x : ℝ) (n : ℕ) :
    1/2 - 1/5 - (16+x^2)*(y-π*n)^2 < A h x y := by
  have h₁ : 1/2 < (2*h-1)/(1+h) :=
    (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have h₂ : 2/(1+y^2) < 1/5 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have h₃ := mul_le_mul_of_nonneg_left (sin_band n y) (show 0 ≤ 16+x^2 by positivity)
  unfold A
  linarith

theorem left_face (hs : Strip n x y) (hn : 1 ≤ n) (hh : 1 < h)
    (hx : x = 16) : 1/5 < A h x y := by
  have hb := hs.in_band hn
  rw [abs_of_pos (show 0 < y by linarith [hs.height hn])] at hb
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h₂
  have hl := A_lower hh (hs.height hn) x n
  rw [hx] at hl ⊢
  linarith

theorem bottom_face (hs : Strip n x y) (hn : 1 ≤ n) (hh : 1 < h)
    (hb : 8*x*(y-π*n) = 1) : 1/4 < A h x y ∧ x^2 * D x y ≤ 65/64 := by
  have hx := hs.1
  have hsq : x^2*(y-π*n)^2 = 1/64 := by
    nlinarith only [congrArg (fun z : ℝ => z^2) hb]
  have hl : 256 ≤ x^2 := by nlinarith
  constructor
  · have hh' := mul_le_mul_of_nonneg_right hl (sq_nonneg (y - π*n))
    linarith [A_lower hh (hs.height hn) x n]
  · have hd : x^2 * (1/(1+x^2)) ≤ 1 := by
      rw [← mul_div_assoc,mul_one]
      exact (div_le_one (by positivity)).mpr (by linarith)
    rw [D,mul_add]
    linarith [mul_le_mul_of_nonneg_left (sin_band n y) (sq_nonneg x)]

theorem bottom_strict (hs : Strip n x y) (hn : 1 ≤ n) (hh : 1 < h)
    (hb : 8*x*(y-π*n) = 1) :
    0 < (1+y^2)*(-1+x^2*A h x y) - 8*x*y*D x y := by
  obtain ⟨ha,hd⟩ := bottom_face hs hn hh hb
  have hx := hs.1
  have hy := hs.height hn
  have hd' : 8*x*D x y ≤ 1 := by
    have hl : 16*x ≤ x^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hl (D_pos x y).le]
  have ha' : 1 ≤ -1+x^2*A h x y := by
    nlinarith [mul_le_mul_of_nonneg_left ha.le (sq_nonneg x)]
  nlinarith [mul_le_mul_of_nonneg_right hd' (show 0 ≤ y by linarith),
    mul_le_mul_of_nonneg_left ha' (show 0 ≤ 1+y^2 by positivity)]

theorem strip_signs (hH : BandScore U H) (M : ℕ) (hn : 1 ≤ n) (hu : ¬ U e n)
    (hs : Strip n x y) :
    let z : Pt := ![x,y]
    let v := field M H e z
    (x = 16 → 0 < v 0) ∧ v 1 < 0 ∧
      (8*x*(y-π*n) = 1 → 0 < 8*(v 0*(y-π*n) + x*v 1)) := by
  have hh := hH.missing e n hu x y (hs.in_band hn)
  have hk := factor_pos M (hH.nonneg e x y) x y
  have hy : 0 < y := by linarith [hs.height hn]
  refine ⟨fun hx => ?_, mul_neg_of_neg_of_pos (rate_y_neg M (hH.nonneg e x y) x y) hy,
    fun hb => ?_⟩
  · have ht : 0 < -1+x^2*A (H e x y) x y := by
      have ha := left_face hs hn hh hx
      rw [hx] at ha ⊢
      linarith
    exact mul_pos (mul_pos hk (mul_pos (by positivity) ht)) (show 0 < x by linarith)
  · simp only [field,rate,Matrix.cons_val_zero,Matrix.cons_val_one]
    let k := factor M (H e x y) x y
    let B := (1+y^2)*(-1+x^2*A (H e x y) x y)
    have heq : 8*(k*B*x*(y-π*n) + x*(k*(-D x y)*y)) = k*(B - 8*x*y*D x y) := by
      linear_combination k*B*hb
    exact heq.symm ▸ mul_pos hk (bottom_strict hs hn hh hb)

theorem disk_strip {b : ℝ} (hb : |b-π*n-1/80| < 1/2000)
    (hx : |x-24| ≤ 1/1000) (hy : |y-b| ≤ 1/1000) : Strip n x y := by
  rw [abs_lt] at hb
  rw [abs_le] at hx hy
  refine ⟨by linarith,?_,by linarith⟩
  nlinarith [mul_nonneg (show 0 ≤ x-23 by linarith)
    (show 0 ≤ y-π*n-11/1000 by linarith)]

end Plane.Escape
