import Plane.NetUpper

/-!
# Estimates for planar Taylor programs

Pairing the two exponents enumerates all monomials. A tail estimate
by total degree gives a tail estimate in this enumeration. Enlarging
the radius by a factor of two pays for all differences of monomials,
including both coordinates.
-/
noncomputable section
namespace Plane.Euler.Net.Series
open Filter Topology Finset

def degree (k : ℕ) := k.unpair.1 + k.unpair.2

def mono (k : ℕ) (x : Pt) := x 0 ^ k.unpair.1 * x 1 ^ k.unpair.2

def term (a : ℕ → Pt) (x : Pt) (k : ℕ) := mono k x • a k

def weight (a : ℕ → Pt) (R : ℕ) (k : ℕ) := (R:ℝ)^degree k * ‖a k‖

def Represents (a : ℕ → Pt) (F : Pt → Pt) : Prop :=
  ∀ x, HasSum (term a x) (F x)

def Tail (a : ℕ → Pt) (R d N : ℕ) : Prop :=
  ∀ m, N ≤ m → ∑ k ∈ Ico N m, weight a R k ≤ (1:ℝ)/d

variable {a : ℕ → Pt} {F : Pt → Pt} {R d N : ℕ} {x y : Pt}

theorem tail_of_degree
    (h : ∀ s : Finset ℕ, (∀ k ∈ s, N ≤ degree k) →
      ∑ k ∈ s, weight a R k ≤ (1:ℝ)/d) : Tail a R d ((N+1)^2) := by
  intro m _
  apply h
  intro k hk
  have hp := Nat.pair_lt_max_add_one_sq k.unpair.1 k.unpair.2
  rw [Nat.pair_unpair] at hp
  have hl := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
    ((mem_Ico.mp hk).1.trans_lt hp)
  unfold degree
  omega

theorem abs_mono (k : ℕ) {r : ℝ} (hx : ‖x‖ ≤ r) : |mono k x| ≤ r^degree k := by
  have h := (norm_nonneg _).trans hx
  rw [mono,abs_mul,abs_pow,abs_pow,degree,pow_add]
  gcongr
  · exact (norm_le_pi_norm x 0).trans hx
  · exact (norm_le_pi_norm x 1).trans hx

private theorem mul_diff {r : ℝ} (hr : 1 ≤ r) (hy : ‖y‖ ≤ r)
    (i : Fin 2) {b c : ℝ} {n : ℕ} (hb : |b| ≤ r^n)
    (hc : |b-c| ≤ (2*r)^n * ‖x-y‖) :
    |b*x i-c*y i| ≤ (2*r)^(n+1) * ‖x-y‖ := by
  have hr₀ : 0 ≤ r := by linarith
  have hd : |x i-y i| ≤ ‖x-y‖ := norm_le_pi_norm (x-y) i
  have he : |y i| ≤ r := (norm_le_pi_norm y i).trans hy
  have ht : r^n ≤ (2*r)^n := pow_le_pow_left₀ hr₀ (by linarith) n
  rw [show b*x i-c*y i = b*(x i-y i)+(b-c)*y i by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,pow_succ]
  refine (add_le_add (mul_le_mul (hb.trans ht) hd (abs_nonneg _) (by positivity))
    (mul_le_mul hc he (abs_nonneg _) (by positivity))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (2*r)^n * ‖x-y‖)]

theorem mono_diff (k : ℕ) {r : ℝ} (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |mono k x-mono k y| ≤ (2*r)^degree k * ‖x-y‖ := by
  have ht : 0 ≤ r := by linarith
  have hx' (i j : ℕ) : |x 0^i*x 1^j| ≤ r^(i+j) := by
    simpa only [mono,degree,Nat.unpair_pair] using abs_mono (Nat.pair i j) hx
  unfold mono degree
  generalize k.unpair.1 = i
  generalize k.unpair.2 = j
  induction j with
  | succ j ih =>
    simpa only [pow_succ,← mul_assoc,Nat.add_succ] using mul_diff hr hy 1 (hx' i j) ih
  | zero =>
    simp only [pow_zero,mul_one,Nat.add_zero]
    induction i with
    | zero => simp
    | succ i ih =>
      have hi : |x 0^i| ≤ r^i := by simpa using hx' i 0
      rw [pow_succ,pow_succ]
      exact mul_diff hr hy 0 hi ih

theorem approximate (hf : Represents a F) (h : Tail a R d N) (hx : ‖x‖ ≤ R) :
    ‖(∑ k ∈ range N, term a x k) - F x‖ ≤ (1:ℝ)/d := by
  rw [norm_sub_rev]
  apply le_of_tendsto (((hf x).tendsto_sum_nat.sub_const _).norm)
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [← sum_Ico_eq_sub _ hm]
  refine (norm_sum_le ..).trans ((sum_le_sum fun k _ => ?_).trans (h m hm))
  rw [term,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_mono k hx) (norm_nonneg _)

theorem bounds {M : ℕ} (hf : Represents a F)
    (h : ∀ᶠ m in atTop, ∑ k ∈ range m, weight a (2*(R+1)) k ≤ (M:ℝ)) :
    Bounds F R M := by
  constructor
  · intro x hx
    apply le_of_tendsto (hf x).tendsto_sum_nat.norm
    filter_upwards [h] with m hm
    refine (norm_sum_le ..).trans ((sum_le_sum fun k _ => ?_).trans hm)
    rw [term,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_mono k (by push_cast; linarith)) (norm_nonneg _)
  · intro x y hx hy
    apply le_of_tendsto ((hf x).tendsto_sum_nat.sub (hf y).tendsto_sum_nat).norm
    filter_upwards [h] with m hm
    rw [← sum_sub_distrib]
    refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
    rw [sum_mul]
    apply sum_le_sum
    intro k _
    rw [term,term,← sub_smul,norm_smul,Real.norm_eq_abs,weight]
    push_cast
    rw [mul_right_comm _ ‖a k‖]
    exact mul_le_mul_of_nonneg_right (mono_diff k (by simp) hx hy) (norm_nonneg _)

theorem local_lipschitz (h : ∀ R, ∃ M, Bounds F R M) : LocallyLipschitz F := by
  intro x
  obtain ⟨R,hR⟩ := exists_nat_gt ‖x‖
  obtain ⟨M,hm⟩ := h R
  refine ⟨M,Metric.closedBall 0 ((R:ℝ)+1),Metric.closedBall_mem_nhds_of_mem
    (mem_ball_zero_iff.mpr (by linarith)),lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro y hy z hz
  rw [NNReal.coe_natCast]
  exact hm.lip y z (mem_closedBall_zero_iff.mp hy) (mem_closedBall_zero_iff.mp hz)

end Plane.Euler.Net.Series
