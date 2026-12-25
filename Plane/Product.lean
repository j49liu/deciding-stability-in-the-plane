import Mathlib

/-! # The entire products used for interpolation
A filter on the positive indices gives both the even base product
and every product with a single factor omitted.
-/
noncomputable section
namespace Plane.Interpolation
open Filter Topology Metric Set
open scoped Classical ComplexConjugate

def D (S : ℕ → Prop) (n : ℕ) (z : ℂ) :=
  if S (n+1) then -((z / ((n:ℂ)+1))^(2*(n+1))) else 0

def B (S : ℕ → Prop) (z : ℂ) := ∏' n, (1 + D S n z)

def bound (R : ℝ) (n : ℕ) := (R / ((n:ℝ)+1))^(2*(n+1))

def cap (R : ℝ) := Real.exp (∑' n, bound R n)

variable (S : ℕ → Prop)

theorem le_bound {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖D S n z‖ ≤ bound R n := by
  have hR := (norm_nonneg z).trans hz
  unfold D bound
  split
  · rw [norm_neg,norm_pow,norm_div,show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by
      simpa using Complex.norm_natCast (n+1)]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz (by positivity)) _
  · rw [norm_zero]; positivity

theorem summable_bound {R : ℝ} (hR : 0 ≤ R) : Summable (bound R) := by
  have hu := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply hu.of_norm_bounded_eventually
  obtain ⟨N,hN⟩ := exists_nat_gt (2*R)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh : R / (n+1:ℝ) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (N:ℝ) ≤ n by exact_mod_cast hn]
  rw [Real.norm_eq_abs,bound,abs_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (by positivity) hh _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

theorem summable (z : ℂ) : Summable fun n => ‖D S n z‖ :=
  (summable_bound (norm_nonneg z)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (le_bound S le_rfl)

theorem converges (z : ℂ) : HasProd (fun n => 1 + D S n z) (B S z) :=
  (multipliable_one_add_of_summable (summable S z)).hasProd

theorem entire : Differentiable ℂ (B S) := by
  have hd (n : ℕ) : Differentiable ℂ (D S n) := by
    unfold D
    by_cases h : S (n+1) <;> simp only [h,ite_true,ite_false] <;> fun_prop
  intro z
  let R := ‖z‖+1
  have hr : z ∈ ball (0:ℂ) R := by simp [R]
  have h := Summable.hasProdUniformlyOn_nat_one_add (f := D S)
    (isCompact_closedBall (0:ℂ) R) (summable_bound (show 0 ≤ R by unfold R; positivity))
    (.of_forall fun n x hx => le_bound S (by simpa using hx) n)
    (fun i => (hd i).continuous.continuousOn)
  have hu := (h.tendstoUniformlyOn.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  exact (hu.differentiableOn (.of_forall (by intro s; fun_prop)) isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds hr)

theorem bounded {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) : ‖B S z‖ ≤ cap R := by
  apply le_of_tendsto (converges S z).norm
  filter_upwards with s
  calc
    _ ≤ ∏ n ∈ s, Real.exp (bound R n) := by
      apply Finset.prod_le_prod₀ (by intros; positivity)
      intro n _
      have := Real.add_one_le_exp (bound R n)
      have h := norm_add_le (1:ℂ) (D S n z)
      rw [norm_one] at h
      linarith [le_bound S hz n]
    _ ≤ _ := by
      rw [← Real.exp_sum,cap,Real.exp_le_exp]
      exact (summable_bound ((norm_nonneg z).trans hz)).sum_le_tsum s
        (fun i _ => (norm_nonneg _).trans (le_bound S hz i))

theorem vanishes (z : ℂ) (n : ℕ) (h : 1 + D S n z = 0) : B S z = 0 := by
  refine tendsto_nhds_unique (converges S z) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop ({n} : Finset ℕ)] with s hs
  exact (Finset.prod_eq_zero (hs (Finset.mem_singleton_self n)) h).symm

theorem real (x : ℝ) : ((B S x).re : ℂ) = B S x := by
  apply Complex.conj_eq_iff_re.mp
  have hh : Continuous (conj : ℂ → ℂ) := Complex.continuous_conj
  apply tendsto_nhds_unique (hh.continuousAt.tendsto.comp (converges S x))
  apply (converges S x).congr'
  filter_upwards with s
  simp [D,apply_ite]



@[simp] theorem origin : B S 0 = 1 := by
  simp [B,D,show ∀ n : ℕ, 2*(n+1) ≠ 0 by intro n; omega]

theorem even (z : ℂ) : B S (-z) = B S z := by
  apply tprod_congr
  intro n
  simp [D,neg_div,pow_mul]

theorem zero_iff {x : ℝ} (hx : 0 < x) :
    B S x = 0 ↔ ∃ n : ℕ, S (n+1) ∧ x = (n:ℝ)+1 := by
  constructor
  · intro h
    by_contra hn
    apply tprod_one_add_ne_zero_of_summable (f := fun n => D S n x) _ (summable S x) h
    intro n hv
    by_cases hs : S (n+1)
    · rw [D,ite_eq_left hs,← sub_eq_add_neg] at hv
      have hp : (x / ((n:ℝ)+1))^(2*(n+1)) = 1 := by
        apply Complex.ofReal_injective
        push_cast
        exact (sub_eq_zero.mp hv).symm
      have ha : x / ((n:ℝ)+1) = 1 :=
        (pow_left_inj₀ (by positivity) zero_le_one (by omega : 2*(n+1) ≠ 0)).mp
          (by simpa using hp)
      exact hn ⟨n,hs,(div_eq_one_iff_eq (by positivity)).mp ha⟩
    · simp [D,hs] at hv
  · rintro ⟨n,hs,rfl⟩
    apply vanishes S _ n
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp [D,hs,hn]

end Plane.Interpolation
