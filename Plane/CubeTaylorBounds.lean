import Plane.CubeTaylorGrid

/-! # Taylor estimates on finite cubes -/
noncomputable section
namespace Plane.Pad.Power
open Euler Finset Filter
variable {n : ℕ} {A : Multi n → Space n} {F : Space n → Space n}
  {p : Program n} {e N R d : ℕ} {x y : Space n}

private theorem mono_bound {m : ℕ} {x : Cube.V m} {r : ℝ} (hx : ‖x‖ ≤ r)
    (v : Fin m → ℕ) (s : Finset (Fin m)) :
    |∏ i ∈ s, x i ^ v i| ≤ r^(∑ i ∈ s, v i) := by
  rw [Finset.abs_prod,← prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  intro i _
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm x i).trans hx) _

private theorem times_var {m : ℕ} {x y : Cube.V m} {r : ℝ} (hr : 1 ≤ r) (hy : ‖y‖ ≤ r)
    (i : Fin m) {b c : ℝ} {j : ℕ} (hb : |b| ≤ r^j)
    (hc : |b-c| ≤ (2*r)^j * ‖x-y‖) :
    |b*x i-c*y i| ≤ (2*r)^(j+1) * ‖x-y‖ := by
  have hr₀ : 0 ≤ r := by linarith
  have hd : |x i-y i| ≤ ‖x-y‖ := norm_le_pi_norm (x-y) i
  have he : |y i| ≤ r := (norm_le_pi_norm y i).trans hy
  have ht : r^j ≤ (2*r)^j := pow_le_pow_left₀ hr₀ (by linarith) j
  rw [show b*x i-c*y i = b*(x i-y i)+(b-c)*y i by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,pow_succ]
  refine (add_le_add (mul_le_mul (hb.trans ht) hd (abs_nonneg _) (by positivity))
    (mul_le_mul hc he (abs_nonneg _) (by positivity))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (2*r)^j * ‖x-y‖)]

private theorem mono_difference {m : ℕ} {x y : Cube.V m} {r : ℝ} (hr : 1 ≤ r)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (v : Fin m → ℕ) (s : Finset (Fin m)) :
    |(∏ i ∈ s, x i ^ v i) - (∏ i ∈ s, y i ^ v i)| ≤ (2*r)^(∑ i ∈ s, v i) * ‖x-y‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,mul_comm (x i ^ _),mul_comm (y i ^ _),
      add_comm (v i)]
    generalize v i = j
    induction j with
    | zero => simpa using ih
    | succ j h =>
      rw [pow_succ,pow_succ (y i),← mul_assoc,← mul_assoc,← Nat.add_assoc]
      apply times_var hr hy i _ h
      rw [abs_mul,abs_pow,pow_add]
      exact mul_le_mul (mono_bound hx v s)
        (pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm x i).trans hx) _)
        (by positivity) (pow_nonneg ((norm_nonneg _).trans hx) _)

theorem abs_mono (k : Multi n) {r : ℝ} (hx : ‖x‖ ≤ r) :
    |monomial x k| ≤ r^degree k := by
  rw [mono_vec,degree_vec]
  exact mono_bound (((sep n).symm.norm_map _).trans_le hx) _ _

theorem mono_diff (k : Multi n) {r : ℝ} (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |monomial x k - monomial y k| ≤ (2*r)^degree k * ‖x-y‖ := by
  rw [mono_vec,mono_vec,degree_vec,← (sep n).symm.norm_map (x-y),map_sub]
  exact mono_difference hr (((sep n).symm.norm_map _).trans_le hx)
    (((sep n).symm.norm_map _).trans_le hy) _ _

def term (A : Multi n → Space n) (x : Space n) (k : ℕ) :=
  monomial x (enumerate n k) • A (enumerate n k)

def weight (A : Multi n → Space n) (R k : ℕ) :=
  (R:ℝ)^degree (enumerate n k) * ‖A (enumerate n k)‖

theorem ExactName.series (h : ExactName p e A F) (x : Space n) :
    Tendsto (fun m => ∑ k ∈ range m, term A x k) atTop (nhds (F x)) :=
  ((enumerate n).hasSum_iff.mpr (h.represents x)).tendsto_sum_nat

theorem interval (h : AbsoluteTail A R d N) (m : ℕ) :
    ∑ k ∈ Ico (cut n N) m, weight A R k ≤ (1:ℝ)/2^d := by
  have ht := h ((Ico (cut n N) m).image (enumerate n)) (by
    intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    exact cut_le n N k (mem_Ico.mp hk).1)
  rw [sum_image (enumerate n).injective.injOn] at ht
  exact ht

theorem ExactName.estimate (h : ExactName p e A F) (ht : AbsoluteTail A R d N)
    (hd : 0 < d) (hx : ‖x‖ ≤ R) :
    ‖(∑ k ∈ range (cut n N), term A x k) - F x‖ ≤ (1:ℝ)/d := by
  rw [norm_sub_rev]
  apply le_of_tendsto (((h.series x).sub_const _).norm)
  filter_upwards [eventually_ge_atTop (cut n N)] with m hm
  rw [← sum_Ico_eq_sub _ hm]
  refine (norm_sum_le ..).trans ((sum_le_sum fun k _ => ?_).trans ((interval ht m).trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le))))
  rw [term,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_mono _ hx) (norm_nonneg _)

theorem ExactName.bounds {M : ℕ} (h : ExactName p e A F)
    (ht : AbsoluteTail A (2*(R+1)) 1 N)
    (hc : ∀ k < cut n N, weight A (2*(R+1)) k ≤ (M:ℝ)) :
    Bounds F R (cut n N * M + 1) := by
  have hb : ∀ᶠ m in atTop, ∑ k ∈ range m, weight A (2*(R+1)) k ≤ ↑(cut n N * M + 1 : ℕ) := by
    filter_upwards [eventually_ge_atTop (cut n N)] with m hm
    rw [← sum_range_add_sum_Ico _ hm,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    refine add_le_add ?_ ((interval ht m).trans (by norm_num))
    simpa using sum_le_sum (s := range (cut n N))
      (fun k hk => hc k (mem_range.mp hk))
  constructor
  · intro x hx
    apply le_of_tendsto (h.series x).norm
    filter_upwards [hb] with m hm
    refine (norm_sum_le ..).trans ((sum_le_sum fun k _ => ?_).trans hm)
    rw [term,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_mono _ (by push_cast; linarith)) (norm_nonneg _)
  intro x y hx hy
  apply le_of_tendsto ((h.series x).sub (h.series y)).norm
  filter_upwards [hb] with m hm
  rw [← sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
  rw [sum_mul]
  apply sum_le_sum
  intro k _
  rw [term,term,← sub_smul,norm_smul,Real.norm_eq_abs,weight]
  push_cast
  rw [mul_right_comm _ ‖A _‖]
  exact mul_le_mul_of_nonneg_right (mono_diff _ (by simp) hx hy) (norm_nonneg _)

end Plane.Pad.Power
