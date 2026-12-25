import Plane.ReturnInterpolation
import Plane.FlowGevrey

/-!
# Complex damping on a quarter-disk

The positive logarithmic cost of the interpolation factors is quadratic.
A single cubic term of the exponential gives an explicit primitive
recursive threshold in the program index.
-/

namespace Plane.Interpolation
open Majorant

variable {R : ℕ → ℕ → Prop} (w : Schedule R)

/-- The cutoff has no dependence on the enumerated events. -/
def dampingThreshold (e : ℕ) := 192 * (2+80*(2^e*2^e))

theorem dampingThreshold_pr : Primrec dampingThreshold :=
  Primrec.nat_mul.comp (.const 192) (Primrec.nat_add.comp (.const 2)
    (Primrec.nat_mul.comp (.const 80) (Primrec.nat_mul.comp (pow_pr 2) (pow_pr 2))))

theorem dampingThreshold_large (e : ℕ) : (3:ℝ) ≤ dampingThreshold e := by
  unfold dampingThreshold
  exact_mod_cast (show 3 ≤ 192 * (2+80*(2^e*2^e)) from by omega)

private theorem quadratic_series (k : ℕ) (hk : 1 ≤ k) :
    (series k : ℝ) ≤ 10 * (k:ℝ)^2 := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold series product
  push_cast
  nlinarith

private theorem disk_geometry {U : ℝ} {z : ℂ} (hu : 3 ≤ U)
    (hz : ‖z - ((U-1:ℝ) : ℂ)‖ ≤ 1/4) :
    ‖z‖ ≤ U ∧ Real.exp (U/2)/2 ≤ (Complex.exp z).re := by
  have hr := (Complex.abs_re_le_norm _).trans hz
  have hi := (Complex.abs_im_le_norm _).trans hz
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hr hi
  have hre : U/2 ≤ z.re := by linarith [(abs_le.mp hr).1]
  have hcos : 1/2 ≤ Real.cos z.im := by
    have h := abs_le.mp hi
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := z.im),h.1,h.2]
  constructor
  · have ha : ‖z‖ ≤ ‖z - ((U-1:ℝ) : ℂ)‖ + ‖((U-1:ℝ) : ℂ)‖ := by
      simpa using norm_add_le (z - ((U-1:ℝ) : ℂ)) ((U-1:ℝ) : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ U-1)] at ha
    linarith
  · rw [Complex.exp_re,div_eq_mul_one_div]
    exact mul_le_mul (Real.exp_le_exp.mpr hre) hcos (by norm_num) (Real.exp_pos _).le

private theorem interpolation_squares {z : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (e : ℕ) (hz : ‖z‖ ≤ k) (hz' : ‖(2:ℂ)^e*z‖ ≤ k) :
    ‖I z^2 + A w ((2:ℂ)^e*z)^2‖ ≤ Real.exp (1+20*(k:ℝ)^2) := by
  have hp : product k ≤ series k := Nat.le_add_left _ _
  have hi : ‖I z‖ ≤ Real.exp (10*(k:ℝ)^2) :=
    (B_le Odd hz).trans (Real.exp_le_exp.mpr ((Nat.cast_le.mpr hp).trans (quadratic_series k hk)))
  have ha := (A_le w hz').trans (Real.exp_le_exp.mpr (quadratic_series k hk))
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow,norm_pow]
  apply add_bound
  · refine (pow_le_pow_left₀ (norm_nonneg _) hi _).trans_eq ?_
    rw [sq,← Real.exp_add]
    congr 1
    ring
  · refine (pow_le_pow_left₀ (norm_nonneg _) ha _).trans_eq ?_
    rw [sq,← Real.exp_add]
    congr 1
    ring

private theorem absorption (e : ℕ) {U : ℝ} (hu : (dampingThreshold e : ℝ) ≤ U) :
    2 + 20 * ((2^e * ⌈U⌉₊ : ℕ) : ℝ)^2 ≤ Real.exp (U/2)/4 := by
  have hu3 := (dampingThreshold_large e).trans hu
  have hc : (⌈U⌉₊ : ℝ) ≤ 2*U := by linarith [Nat.ceil_lt_add_one (show 0 ≤ U by linarith)]
  have he := Real.pow_div_factorial_le_exp (U/2) (by linarith) 3
  norm_num [Nat.factorial] at he
  unfold dampingThreshold at hu
  push_cast at hu ⊢
  have hu' := mul_le_mul_of_nonneg_right hu (sq_nonneg U)
  have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 2^e * ⌈U⌉₊ by positivity)
    (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 2^e)) 2
  linarith [show 1 ≤ U^2 by nlinarith]

theorem damping_of_large (e : ℕ) {U : ℝ} (hu : (dampingThreshold e : ℝ) ≤ U)
    {z : ℂ} (hz : ‖z - ((U-1:ℝ) : ℂ)‖ ≤ 1/4) :
    ‖extension w e z‖ ≤ Plane.Gevrey.damping (1/4) U := by
  have hu3 := (dampingThreshold_large e).trans hu
  obtain ⟨hr,he⟩ := disk_geometry hu3 hz
  let k := 2^e * ⌈U⌉₊
  have hk : ‖(2:ℂ)^e*z‖ ≤ k := by
    unfold k
    rw [norm_mul,norm_pow,Complex.norm_ofNat]
    push_cast
    exact mul_le_mul_of_nonneg_left (hr.trans (Nat.le_ceil _)) (by positivity)
  have hu' : U ≤ k := (Nat.le_ceil U).trans (Nat.cast_le.mpr
    (Nat.le_mul_of_pos_left _ (by positivity)))
  have hp : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith)
  have hs := interpolation_squares w hp e (hr.trans hu') hk
  unfold extension Plane.Gevrey.damping
  rw [norm_mul,Complex.norm_exp,Complex.sub_re,Complex.one_re]
  refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have ha : 2 + 20*(k:ℝ)^2 ≤ Real.exp (U/2)/4 := absorption e hu
  linarith [Real.exp_le_exp.mpr (show (1:ℝ)/4*U ≤ U/2 by linarith)]

theorem damping (e : ℕ) : ∃ U₀ : ℝ, 1 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
    ∀ z : ℂ, ‖z - ((U-1:ℝ) : ℂ)‖ ≤ 1/4 →
      ‖extension w e z‖ ≤ Plane.Gevrey.damping (1/4) U :=
  ⟨dampingThreshold e,by linarith [dampingThreshold_large e],
    fun _ hu _ hz => damping_of_large w e hu hz⟩

end Plane.Interpolation
