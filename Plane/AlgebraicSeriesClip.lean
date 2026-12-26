import Plane.AlgebraicSeries

/-!
# A globally Lipschitz representative of a Taylor germ

Clipping both coordinates to the half-radius square preserves the
analytic field on its interior. On that square the absolute majorant
also bounds the first differences of all partial sums.
-/
noncomputable section
namespace Plane.AlgebraicSeries
open Euler Euler.Net ChooseRay Filter Topology Finset

def halfIndex (d : ℕ) := 2*d+1

theorem rad_half (d : ℕ) : rad (halfIndex d) = rad d / 2 := by
  simp only [rad,halfIndex,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  ring

def clip (d : ℕ) (x : Pt) : Pt := fun i => min (max (x i) (-rad (halfIndex d))) (rad (halfIndex d))

lemma clip_le (d : ℕ) (x : Pt) : ‖clip d x‖ ≤ rad (halfIndex d) := by
  have hp := rad_pos (halfIndex d)
  apply (pi_norm_le_iff_of_nonneg hp.le).mpr
  intro i
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_min (le_max_right ..) (by linarith),min_le_right ..⟩

lemma clip_eq {d : ℕ} {x : Pt} (h : ‖x‖ ≤ rad (halfIndex d)) : clip d x = x := by
  funext i
  obtain ⟨hl,hr⟩ := abs_le.mp ((norm_le_pi_norm x i).trans h)
  rw [clip,max_eq_left hl,min_eq_left hr]

lemma clip_lip (d : ℕ) (x y : Pt) : ‖clip d x - clip d y‖ ≤ ‖x-y‖ := by
  let r := rad (halfIndex d)
  have hl : LipschitzWith 1 (fun z : ℝ => min (max z (-r)) r) := by
    simpa [id] using (LipschitzWith.id.max (LipschitzWith.const (-r))).min (LipschitzWith.const r)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have he := hl.dist_le_mul (x i) (y i)
  rw [dist_eq_norm,dist_eq_norm] at he
  simpa [r,clip] using he.trans (show (↑(1 : NNReal):ℝ) * ‖x i - y i‖ ≤ ‖x-y‖ by
    simpa only [NNReal.coe_one,one_mul,Pi.sub_apply] using norm_le_pi_norm (x-y) i)

variable {A : Index → Pt} {F : Pt → Pt} {d C : ℕ}

private lemma pow_factor (d i : ℕ) :
    (i:ℝ) * rad (halfIndex d) ^ (i-1) ≤ rad d ^ i * ((d:ℝ)+1) := by
  have hr := rad_pos d
  cases i with
  | zero => simp;positivity
  | succ i =>
    rw [rad_half,Nat.succ_sub_one,pow_succ,div_pow]
    have h : (↑(i+1:ℕ):ℝ) ≤ 2^i := by exact_mod_cast (Nat.lt_two_pow_self (n := i))
    have he : rad d * ((d:ℝ)+1) = 1 := by rw [rad];field_simp
    rw [mul_assoc,he,mul_one,mul_div_assoc',div_le_iff₀ (by positivity)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right h (pow_nonneg hr.le i)

theorem Majorant.lip (h : Majorant A (rad d) C)
    (hf : ∀ z, ‖z‖ ≤ rad d → HasSum (term A z) (F z)) (x y : Pt) :
    ‖F (clip d x) - F (clip d y)‖ ≤ (C:ℝ) * ((d:ℝ)+1) * ‖x-y‖ := by
  have hb (x : Pt) := (grouped (hf _ ((clip_le d x).trans (rad_anti (by unfold halfIndex; omega))))).tendsto_sum_nat
  apply le_of_tendsto ((hb x).sub (hb y)).norm
  filter_upwards with n
  rw [← sum_sub_distrib]
  have hr := rad_pos d
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.rows hr.le (range n)) (by positivity)) (norm_nonneg _)))
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro i hi
  refine ((series A i).norm_image_sub_le (fun _ => clip d x) (fun _ => clip d y)).trans ?_
  rw [Fintype.card_fin]
  have hxy := (pi_norm_const_le (ι := Fin i) (clip d x - clip d y)).trans (clip_lip d x y)
  refine mul_le_mul ?_ hxy (norm_nonneg _) (by positivity)
  rw [mul_assoc,mul_comm (rad d ^ i),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine le_trans ?_ (pow_factor d i)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (max_le ((pi_norm_const_le _).trans (clip_le d x))
      ((pi_norm_const_le _).trans (clip_le d y))) _) (by positivity)

theorem Majorant.bounds (h : Majorant A (rad d) C)
    (hf : ∀ z, ‖z‖ ≤ rad d → HasSum (term A z) (F z)) (hz : F 0 = 0) (R : ℕ) :
    Bounds (F ∘ clip d) R (C*(d+1)) := by
  have hl := h.lip hf
  constructor
  · intro x _
    have ht : ‖clip d x‖ ≤ 1 := by
      exact (clip_le d x).trans (by rw [rad,div_le_one (by positivity)];simp)
    have hu := hl (clip d x) 0
    rw [clip_eq (clip_le d x),clip_eq (x := 0) (by simpa using (rad_pos (halfIndex d)).le),hz,
      sub_zero,sub_zero] at hu
    push_cast
    exact hu.trans (mul_le_of_le_one_right (by positivity) ht)
  · intro x y _ _
    push_cast
    exact hl x y

theorem Majorant.analytic (h : Majorant A (rad d) C)
    (hf : ∀ z, ‖z‖ ≤ rad d → HasSum (term A z) (F z)) {z : Pt}
    (hz : ‖z‖ < rad (halfIndex d)) : AnalyticAt ℝ (F ∘ clip d) z := by
  have hb := h.onBall (rad_pos d) hf
  have he : F =ᶠ[𝓝 z] (F ∘ clip d) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz] with x hx
    exact congrArg F (clip_eq hx.le).symm
  refine (hb.analyticAt_of_mem ?_).congr he
  rw [ENNReal.ofReal_eq_coe_nnreal (rad_pos d).le,mem_eball_zero_iff,enorm_lt_coe]
  exact hz.trans_le (rad_anti (by unfold halfIndex;omega))

end Plane.AlgebraicSeries
