import Plane.NetRoutines

/-! # Rational points in the Euclidean plane and comparisons with rational radii -/
noncomputable section
namespace Plane.Euler.Disk
open Scalar.Numeric Plane.Euler.Net

def point (i : ℕ) : ℂ := ⟨pt i 0, pt i 1⟩
def vec (z : ℂ) : Pt := ![z.re,z.im]
def origin := Encodable.encode (natQ 0,natQ 0)

@[simp] theorem point_zero : point origin = 0 := by
  apply Complex.ext <;> simp only [point,origin,pt_zero,pt_one,unpack_encode,nat_val,
    Nat.cast_zero,Complex.zero_re,Complex.zero_im]

@[simp] theorem point_re (i : ℕ) : (point i).re = val (unpack i).1 := rfl
@[simp] theorem point_im (i : ℕ) : (point i).im = val (unpack i).2 := rfl

@[simp] theorem vec_zero (z : ℂ) : vec z 0 = z.re := rfl
@[simp] theorem vec_one (z : ℂ) : vec z 1 = z.im := rfl

theorem vec_le (z : ℂ) : ‖vec z‖ ≤ ‖z‖ := by
  rw [norm_point,vec_zero,vec_one]
  exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem vec_sub (z w : ℂ) : ‖vec z - vec w‖ ≤ ‖z-w‖ := by
  have he : vec z - vec w = vec (z-w) := by funext i; fin_cases i <;> rfl
  rw [he]
  exact vec_le _

theorem point_le (z : ℂ) : ‖z‖ ≤ 2 * ‖vec z‖ := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [norm_point,vec_zero,vec_one,two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

theorem sub_le (z : ℂ) (i : ℕ) : ‖z-point i‖ ≤ 2 * ‖vec z - pt i‖ := by
  have he : vec (z-point i) = vec z - pt i := by funext k; fin_cases k <;> rfl
  rw [← he]
  exact point_le _

def sqQ (v : QCode) := mulQ v v
def lenQ (i : ℕ) := addQ (sqQ (unpack i).1) (sqQ (unpack i).2)

theorem sqQ_pr : Primrec sqQ := mulQ_pr.comp .id .id
theorem lenQ_pr : Primrec lenQ := addQ_pr.comp (sqQ_pr.comp (Primrec.fst.comp unpack_pr))
  (sqQ_pr.comp (Primrec.snd.comp unpack_pr))

@[simp] theorem sqQ_val (v : QCode) : val (sqQ v) = val v ^ 2 := by simp [sqQ,sq]

@[simp] theorem lenQ_val (i : ℕ) : val (lenQ i) = ‖point i‖ ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [lenQ,sqQ]

private theorem left_pr : Primrec (fun z : Test => rat z.2.1 z.2.2.1) :=
  rat_pr.comp (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd))

private theorem right_pr : Primrec (fun z : Test => rat z.2.2.2.1 z.2.2.2.2) :=
  rat_pr.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))

theorem near : PrimrecPred (fun z : Test =>
    ‖point z.1‖ + (z.2.2.2.1:ℝ)/z.2.2.2.2 < (z.2.1:ℝ)/z.2.2.1) := by
  have h := subQ_pr.comp left_pr right_pr
  apply ((ltQ_pr.comp (.const (natQ 0)) h).and
    (ltQ_pr.comp (lenQ_pr.comp .fst) (sqQ_pr.comp h))).of_eq
  intro z
  simp only [ltQ_iff,nat_val,Nat.cast_zero,sub_val,rat_val,lenQ_val,sqQ_val,← lt_sub_iff_add_lt]
  exact ⟨fun h => (sq_lt_sq₀ (norm_nonneg _) h.1.le).mp h.2,
    fun hl => ⟨(norm_nonneg _).trans_lt hl,
      (sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hl.le)).mpr hl⟩⟩

theorem far : PrimrecPred (fun z : Test =>
    (z.2.1:ℝ)/z.2.2.1 + (z.2.2.2.1:ℝ)/z.2.2.2.2 < ‖point z.1‖) := by
  have h := addQ_pr.comp left_pr right_pr
  apply (ltQ_pr.comp (sqQ_pr.comp h) (lenQ_pr.comp .fst)).of_eq
  intro z
  simp only [ltQ_iff,add_val,rat_val,lenQ_val,sqQ_val]
  exact sq_lt_sq₀ (by positivity) (norm_nonneg _)

end Plane.Euler.Disk
