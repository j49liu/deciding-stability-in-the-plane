import Plane.Profile
import Plane.ReturnTail

/-!
# Explicit truncation schedules for the interpolation functions

We bound logarithms directly. The truncation order for the fixed
interpolant is quadratic in the input disk radius and linear in the
requested precision. The outer exponential in the profile requires
an exponential bound on complex disks.
-/

noncomputable section
namespace Plane.Interpolation
open Filter Real
open scoped Classical

namespace Majorant

def product (n : ℕ) := 2*n * (2*n+1) + 2
def series (n : ℕ) := n*n+n+product n
def sum (n : ℕ) := 1+series n
def profileSize (e n : ℕ) := (1+4^n) + (1+2*(product n + series (2^e*n)))

variable {z : ℂ} {n : ℕ}

def budget (n k : ℕ) : ℝ :=
  (if k < 2*n then 2*(n:ℝ)+1 else 0) + (1/2 : ℝ)^k

theorem small_index (n k : ℕ) : bound n k ≤ Real.exp (2*n) := by
  have hl : (n : ℝ)/(k+1:ℝ) ≤ Real.exp ((n : ℝ)/(k+1:ℝ)) := by
    linarith [Real.add_one_le_exp ((n : ℝ)/(k+1:ℝ))]
  unfold bound
  refine (pow_le_pow_left₀ (by positivity) hl _).trans_eq ?_
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  field_simp

theorem factor (S : ℕ → Prop) (hz : ‖z‖ ≤ n) (k : ℕ) :
    ‖1 + D S k z‖ ≤ Real.exp (budget n k) := by
  have hh := norm_add_le (1:ℂ) (D S k z)
  rw [norm_one] at hh
  have hl := (le_bound S hz k)
  unfold budget
  split
  next hk =>
    have hu := hl.trans (small_index _ _)
    have h1 : 1 ≤ Real.exp (2*n) := Real.one_le_exp (by positivity)
    refine le_trans (b := Real.exp (2*n+1)) ?_ (Real.exp_le_exp.mpr (by
      exact le_add_of_nonneg_right (by positivity)))
    rw [Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  next hk =>
    have h : (n : ℝ)/((k:ℝ)+1) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [show 2*(n:ℝ) ≤ k by exact_mod_cast le_of_not_gt hk]
    have hb : bound n k ≤ (1/2 : ℝ)^k :=
      (pow_le_pow_left₀ (by positivity) h (2*(k+1))).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    rw [zero_add]
    linarith [Real.add_one_le_exp ((1/2:ℝ)^k)]

theorem total (s : Finset ℕ) (n : ℕ) : (∑ k ∈ s, budget n k) ≤ (product n : ℝ) := by
  have hcard : (s.filter (· < 2*n)).card ≤ 2*n :=
    (Finset.card_le_card (show s.filter (· < 2*n) ⊆ Finset.range (2*n) from
      fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans_eq (Finset.card_range _)
  have hc : ((s.filter (· < 2*n)).card : ℝ) ≤ 2*n := by exact_mod_cast hcard
  have hh := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).sum_le_tsum
    s (fun i _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hh
  unfold budget product
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) (by norm_num at hh; exact hh)

theorem B_le (S : ℕ → Prop) (hz : ‖z‖ ≤ n) :
    ‖B S z‖ ≤ Real.exp (product n) := by
  apply le_of_tendsto (converges S z).norm
  filter_upwards with s
  calc
    _ ≤ ∏ k ∈ s, Real.exp (budget n k) :=
      Finset.prod_le_prod₀ (by intros; positivity) (fun k _ => factor S hz k)
    _ ≤ _ := by rw [← Real.exp_sum,Real.exp_le_exp]; exact total s n

variable {R : ℕ → ℕ → Prop} (w : Schedule R)

theorem A_le (hz : ‖z‖ ≤ n) : ‖A w z‖ ≤ Real.exp (series n) := by
  have hs := ((Real.summable_pow_div_factorial ((n : ℝ)^2)).mul_right (n:ℝ)).mul_right
    (Real.exp (product n))
  have h (t : ℕ) : ‖term w t z‖ ≤ ((n:ℝ)^2) ^ t / (t.factorial:ℝ) * n * Real.exp (product n) := by
    unfold term
    split
    · simp only [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hz 2) t)
          (by positivity)) hz (norm_nonneg _) (by positivity)) (B_le _ hz)
        (norm_nonneg _) (by positivity)
    · rw [norm_zero]; positivity
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hs
  refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum h hs).trans ?_)
  have he : (∑' t, ((n:ℝ)^2)^t / (t.factorial:ℝ)) = Real.exp ((n:ℝ)^2) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_right,tsum_mul_right,he]
  unfold series
  push_cast
  rw [Real.exp_add,Real.exp_add,← sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp (n:ℝ)]) (Real.exp_pos _).le) (Real.exp_pos _).le


theorem exp_nat (n : ℕ) : Real.exp n ≤ (4 : ℝ)^n := by
  simpa only [← Real.exp_nat_mul,mul_one] using
    pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1 ≤ 4 by linarith [Real.exp_one_lt_d9]) n

theorem add_bound {x y q : ℝ} (hx : x ≤ Real.exp q) (hy : y ≤ Real.exp q) :
    x+y ≤ Real.exp (1+q) := by
  rw [Real.exp_add]
  nlinarith [Real.exp_one_gt_d9,Real.exp_pos q]

theorem fixed_le (hz : ‖z‖ ≤ n) : ‖fixed w z‖ ≤ Real.exp (sum n) := by
  refine (norm_add_le ..).trans ?_
  unfold sum
  rw [Nat.cast_add,Nat.cast_one]
  exact add_bound ((B_le Odd hz).trans (Real.exp_le_exp.mpr (by
    exact_mod_cast (show product n ≤ series n from Nat.le_add_left _ _)))) (A_le w hz)

theorem extension_le (e : ℕ) (hz : ‖z‖ ≤ n) :
    ‖extension w e z‖ ≤ Real.exp (profileSize e n) := by
  have houter : ‖Complex.exp (1 - Complex.exp z)‖ ≤ Real.exp ((1+4^n : ℕ) : ℝ) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    push_cast
    exact (norm_sub_le _ _).trans (add_le_add norm_one.le
      ((Complex.norm_exp_le_exp_norm _).trans ((Real.exp_le_exp.mpr hz).trans (exp_nat n))))
  let k := product n + series (2^e*n)
  have hI : ‖I z‖ ≤ Real.exp (k:ℝ) := (B_le Odd hz).trans
    (Real.exp_le_exp.mpr (by exact_mod_cast (show product n ≤ k from Nat.le_add_right ..)))
  have h2 : ‖(2:ℂ)^e*z‖ ≤ ((2^e*n : ℕ) : ℝ) := by
    rw [norm_mul,norm_pow]
    push_cast
    simp only [Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have hA : ‖A w (2^e*z)‖ ≤ Real.exp (k:ℝ) := (A_le w h2).trans
    (Real.exp_le_exp.mpr (by exact_mod_cast (show series (2^e*n) ≤ k from Nat.le_add_left ..)))
  unfold extension profileSize
  rw [norm_mul,Nat.cast_add,Real.exp_add]
  apply mul_le_mul houter _ (norm_nonneg _) (Real.exp_pos _).le
  refine (norm_add_le ..).trans ?_
  rw [norm_pow,norm_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  apply add_bound <;> rw [Real.exp_nat_mul]
  · exact pow_le_pow_left₀ (norm_nonneg _) hI 2
  · exact pow_le_pow_left₀ (norm_nonneg _) hA 2

theorem dyadic (q : ℕ) : Real.exp q ≤ (2:ℝ)^(2*q) := by
  rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  exact exp_nat _

theorem pow_pr (a : ℕ) : Primrec (fun n : ℕ => a^n) := by
  rw [Primrec.nat_iff]
  simpa [Nat.unpaired] using Nat.Primrec.pow.comp
    ((Nat.Primrec.const a).pair Nat.Primrec.id)

theorem product_pr : Primrec product :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) .id)
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id))) (.const 2)

theorem series_pr : Primrec series :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp .id .id) .id) product_pr

theorem sum_pr : Primrec sum := Primrec.nat_add.comp (.const 1) series_pr

theorem profileSize_pr : Primrec₂ profileSize :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (.const 1) ((pow_pr 4).comp .snd))
    (Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (.const 2)
      (Primrec.nat_add.comp (product_pr.comp .snd)
        (series_pr.comp (Primrec.nat_mul.comp ((pow_pr 2).comp .fst) .snd)))))


open Plane.Return.Tail

def fixedN (n p : ℕ) := cutoff (2*sum (2*(n+1))) p
def profileN (e n p : ℕ) := cutoff (2*profileSize e (2*(n+1))) p

theorem fixedN_pr : Primrec₂ fixedN :=
  cutoff_pr.comp (Primrec.nat_mul.comp (.const 2)
    (sum_pr.comp (Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp .fst)))) .snd

theorem profileN_pr : Primrec (fun t : ℕ × ℕ × ℕ => profileN t.1 t.2.1 t.2.2) :=
  cutoff_pr.comp (Primrec.nat_mul.comp (.const 2)
    (profileSize_pr.comp .fst (Primrec.nat_mul.comp (.const 2)
      (Primrec.succ.comp (Primrec.fst.comp .snd))))) (Primrec.snd.comp .snd)

/-- Absolute and pointwise truncation errors on a closed disk. -/
def TailBound (f : ℂ → ℂ) (n p N : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ n →
    Summable (fun k => ‖coeff f (k+N) * z^(k+N)‖) ∧
    (∑' k, ‖coeff f (k+N) * z^(k+N)‖) ≤ 1 / (2:ℝ)^p ∧
    ‖f z - ∑ k ∈ Finset.range N, coeff f k * z^k‖ ≤ 1 / (2:ℝ)^p

theorem tail_of_exp {f : ℂ → ℂ} {q p N : ℕ} (hf : Differentiable ℂ f)
    (hb : ∀ z : ℂ, ‖z‖ ≤ ((2*(n+1) : ℕ) : ℝ) → ‖f z‖ ≤ Real.exp q)
    (hN : cutoff (2*q) p ≤ N) : TailBound f n p N := by
  intro z hz
  refine disk_of_majorant hf (show (0:ℝ) < n+1 by positivity) (fun y hy => ?_) hN
    (hz.trans (by linarith))
  exact (hb _ (by simpa using hy)).trans (dyadic _)

theorem fixed_tail {p N : ℕ} (hN : fixedN n p ≤ N) : TailBound (fixed w) n p N :=
  tail_of_exp (q := sum (2*(n+1))) (fixed_entire w) (fun _ hz => fixed_le w hz) hN

theorem profile_tail {e p N : ℕ} (hN : profileN e n p ≤ N) :
    TailBound (extension w e) n p N :=
  tail_of_exp (q := profileSize e (2*(n+1))) (extends_entire w e)
    (fun _ hz => extension_le w e hz) hN

end Majorant
end Plane.Interpolation
