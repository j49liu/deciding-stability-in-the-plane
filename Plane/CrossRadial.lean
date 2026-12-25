import Plane.CrossFamily
import Plane.Radial
import Plane.Index

/-! # The direct and inverted radial families -/
noncomputable section
namespace Plane.Cross
open Plane.Radial Plane.ODE Real Scalar Set Filter Topology
open scoped ContDiff

abbrev Height := ℕ → ℝ → ℝ

def outside (H : Height) (e : ℕ) (s : ℝ) :=
  -(exp (-s)/(H e 0 - 1)) * (H e s - 1)

def inside (H : Height) (e : ℕ) (σ : ℝ) :=
  damp (fun s => σ * (H e s⁻¹ - 1))

variable {U : ℕ → ℕ → Prop} {H : Height} (h : Classified U H) (e : ℕ)

include h

theorem origin_pos : 0 < H e 0 - 1 := by linarith [h.positive e 0 (by norm_num)]

theorem outside_zero : outside H e 0 = -1 := by
  have hp := origin_pos h e
  simp only [outside,neg_zero,exp_zero,neg_mul,div_mul_cancel₀ _ hp.ne']

theorem outside_smooth : ContDiff ℝ 1 (outside H e) := by
  have hs : ContDiff ℝ 1 (H e) := (h.smooth e).of_le le_top
  unfold outside
  fun_prop

theorem inside_smooth (σ : ℝ) : ContDiff ℝ ∞ (inside H e σ) :=
  ((Amplitude.const σ).mul ((h.formula.inv_amp e).sub (.const 1))).smooth_damp

theorem inside_flat (σ : ℝ) (n : ℕ) : iteratedDeriv n (inside H e σ) 0 = 0 :=
  ((Amplitude.const σ).mul ((h.formula.inv_amp e).sub (.const 1))).flat_damp n

theorem inside_C1 (σ : ℝ) : ContDiff ℝ 1 (inside H e σ) :=
  (inside_smooth h e σ).of_le (by simp)

theorem outside_root (s : ℝ) : outside H e s = 0 ↔ H e s = 1 := by
  have hp := origin_pos h e
  simp [outside,hp.ne',sub_eq_zero]

omit h in
theorem inside_root {σ s : ℝ} (hσ : σ ≠ 0) (hs : 0 < s) :
    inside H e σ s = 0 ↔ H e s⁻¹ = 1 := by
  rw [inside,damp_eq _ hs.ne']
  simp [sub_eq_zero,hσ]

theorem outside_neg {s : ℝ} (hs : 1 < H e s) : outside H e s < 0 :=
  mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (exp_pos _) (origin_pos h e))) (sub_pos.mpr hs)

omit h in
theorem inward {A : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0) :
    x * line A x < 0 ↔ A (x^2) < 0 := by
  rw [line,← mul_assoc,mul_comm x, mul_assoc,← sq]
  exact ⟨fun h => lt_of_not_ge fun hn => (not_lt.mpr (mul_nonneg hn (sq_nonneg _))) h,
    fun h => mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero hx)⟩

theorem outside_gas : Plane.ODE.GAS (field (outside H e)) ↔ ∀ n, ¬ U e n := by
  have hs := outside_smooth h e
  rw [Radial.gas hs,Scalar.gas_iff (line_lip hs) (by simp [line])]
  constructor
  · intro ha n hn
    obtain ⟨t,ht,h₀⟩ := h.large e n hn
    have hp := (Nat.cast_nonneg (α := ℝ) n).trans_lt ht
    have hb := (inward (sqrt_pos.mpr hp).ne').mp (ha _ (sqrt_pos.mpr hp).ne')
    rw [sq_sqrt hp.le,(outside_root h e t).mpr h₀] at hb
    exact lt_irrefl _ hb
  · exact fun he x hx => (inward hx).mpr (outside_neg h e (by linarith [h.high e he (x^2)]))

theorem outside_small {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Plane.ODE.Basin (field (outside H e)) z := by
  apply basin_lift
  apply Scalar.mem_basin_of_sign (line_lip (outside_smooth h e)) (by simp [line])
  intro x hx hle
  rw [abs_of_nonneg (norm_nonneg _)] at hle
  have hb := pow_le_pow_left₀ (abs_nonneg _) (hle.trans hz) 2
  rw [sq_abs] at hb
  exact (inward hx).mpr (outside_neg h e (by linarith [h.positive e (x^2) (by linarith)]))

theorem large_zeros (hi : Set.Infinite {n | U e n}) (R : ℝ) :
    ∃ t, R < t ∧ H e t = 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt R
  obtain ⟨n,hn,hkn⟩ := hi.exists_gt k
  obtain ⟨t,ht,he⟩ := h.large e n hn
  exact ⟨t,(hk.trans (by exact_mod_cast hkn : (k:ℝ) < n)).trans ht,he⟩

theorem small_zeros (hi : Set.Infinite {n | U e n}) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < ε ∧ inside H e σ (x^2) = 0 := by
  obtain ⟨t,ht,he⟩ := large_zeros h e hi (ε^2)⁻¹
  have hp : 0 < t := lt_trans (by positivity) ht
  refine ⟨√t⁻¹,by positivity,(sqrt_lt (by positivity) hε.le).mpr ?_,?_⟩
  · exact (inv_lt_comm₀ hp (by positivity)).mpr ht
  · rw [sq_sqrt (by positivity),inside,damp_eq _ (by positivity)]
    simp [he]

theorem small_sign (hf : Set.Finite {n | U e n}) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, x ≠ 0 → |x| < r →
      0 < inside H e 1 (x^2) ∧ inside H e (-1) (x^2) < 0 := by
  obtain ⟨R,hR⟩ := h.tail e hf
  have h₀ : 0 < |R|+1 := by positivity
  refine ⟨√((|R|+1)⁻¹),by positivity,fun x hx hlt => ?_⟩
  have ht : x^2 < (|R|+1)⁻¹ := by
    simpa [sq_abs] using (lt_sqrt (abs_nonneg _)).mp hlt
  have hp : 0 < x^2 := sq_pos_of_ne_zero hx
  have hq := (lt_inv_comm₀ hp h₀).mp ht
  have he : 0 < H e (x^2)⁻¹ - 1 := by
    have hl : R ≤ |(x^2)⁻¹| := by linarith [le_abs_self R,le_abs_self (x^2)⁻¹]
    linarith [hR _ hl]
  rw [inside,inside,damp_eq _ hp.ne',damp_eq _ hp.ne']
  exact ⟨by positivity,mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) he)
    (exp_pos _)⟩

theorem inside_ls : Plane.ODE.LS (field (inside H e 1)) ↔ Set.Infinite {n | U e n} := by
  have hs := inside_C1 h e 1
  rw [Radial.ls hs,Scalar.ls_iff (line_lip hs) (by simp [line])]
  constructor
  · intro hls hf
    obtain ⟨r,hr,hb⟩ := small_sign h e hf
    obtain ⟨x,hx,hxr,hx'⟩ := (hls r hr).2
    exact (mul_pos (hb x hx.ne' (by rwa [abs_of_pos hx])).1 hx).not_ge hx'
  · intro hi ε hε
    obtain ⟨x,hx,hxe,he⟩ := small_zeros h e hi 1 hε
    exact ⟨⟨-x,neg_lt_neg hxe,neg_neg_of_pos hx,by simp [line,he]⟩,
      ⟨x,hx,hxe,by simp [line,he]⟩⟩

theorem inside_las : Plane.ODE.LAS (field (inside H e (-1))) ↔ Set.Finite {n | U e n} := by
  have hs := inside_C1 h e (-1)
  rw [Radial.las hs,Scalar.las_iff (line_lip hs) (by simp [line])]
  constructor
  · rintro ⟨r,hr,hb⟩
    by_contra! hi
    obtain ⟨x,hx,hxr,he⟩ := small_zeros h e hi (-1) hr
    have h' := (inward hx.ne').mp (hb x hx.ne' (by rwa [abs_of_pos hx]))
    exact h'.ne he
  · intro hf
    obtain ⟨r,hr,hb⟩ := small_sign h e hf
    exact ⟨r,hr,fun x hx hr => (inward hx).mpr (hb x hx hr).2⟩

end Plane.Cross
