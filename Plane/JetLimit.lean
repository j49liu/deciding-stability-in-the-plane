import Plane.JetFold
import Plane.Profile

/-! # Stabilization of the derivative of each fixed order -/
noncomputable section
namespace Plane.Jet
open Filter Metric Topology

theorem jet_limit {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {F : ι → Fn} {f : Fn} (hF : ∀ i, Differentiable ℂ (F i))
    (h : TendstoUniformlyOn F f atTop (ball 0 1)) (k : ℕ) :
    Tendsto (fun i => jet (F i) k) atTop (𝓝 (jet f k)) := by
  have hd (i : ι) (m : ℕ) : Differentiable ℂ (iteratedDeriv m (F i)) := by
    induction m with
    | zero => simpa using hF i
    | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hh : TendstoLocallyUniformlyOn (fun i => iteratedDeriv k (F i))
      (iteratedDeriv k f) atTop (ball 0 1) := by
    induction k with
    | zero => simpa using h.tendstoLocallyUniformlyOn
    | succ k ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (.of_forall fun i => (hd i k).differentiableOn) isOpen_ball
  exact hh.tendsto_at (mem_ball_self zero_lt_one)

theorem stable {g : ℕ → ℂ} {z : ℂ} (h : Tendsto g atTop (𝓝 z)) (k : ℕ)
    (he : ∀ m ≥ k, g (m+1) = g m) : z = g k := by
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop k] with n hn
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact ih.trans (he n hn).symm

theorem mul_vanish {f g : Fn} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {k : ℕ} (h : ∀ j ≤ k, jet g j = 0) : jet (f * g) k = 0 := by
  rw [jet,iteratedDeriv_mul (smooth hf).contDiffAt (smooth hg).contDiffAt]
  apply Finset.sum_eq_zero
  intro j _
  rw [show iteratedDeriv (k-j) g 0 = 0 from h _ (Nat.sub_le _ _),mul_zero]

end Plane.Jet

namespace Plane.Interpolation
open Plane.Jet Filter Topology Metric

theorem d_diff (S : ℕ → Prop) (i : ℕ) : Differentiable ℂ (D S i) := by
  unfold D
  by_cases h : S (i+1) <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem factor_jet (S : ℕ → Prop) (m j : ℕ) (hj : j ≤ m) : jet (D S m) j = 0 := by
  by_cases h : S (m+1)
  · have he : D S m = fun z => -((((m:ℂ)+1)⁻¹)^(2*(m+1))) * z^(2*(m+1)) := by
      funext z
      simp only [D,h,ite_true,div_eq_mul_inv,mul_pow]
      ring
    rw [he,jet,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero,
      ite_eq_right (by omega : j ≠ 2*(m+1))]
    simp
  · rw [show D S m = fun _ => 0 by funext z; simp [D,h],jet,iteratedDeriv_const]
    simp

def finiteProd (S : ℕ → Prop) (N : ℕ) (z : ℂ) :=
  ∏ i ∈ Finset.range N, (1 + D S i z)

theorem product_jet (S : ℕ → Prop) (k : ℕ) :
    jet (B S) k = jet (finiteProd S k) k := by
  have h := Summable.hasProdUniformlyOn_nat_one_add (f := D S)
    (isCompact_closedBall (0:ℂ) 1) (summable_bound zero_le_one)
    (.of_forall fun i x hx => le_bound S (by simpa using hx) i)
    (fun i => (d_diff S i).continuous.continuousOn)
  have hd (s : Finset ℕ) : Differentiable ℂ (fun z => ∏ i ∈ s, (1 + D S i z)) :=
    Differentiable.fun_finsetProd fun i _ => (differentiable_const _).add (d_diff S i)
  have hl := (jet_limit hd (h.tendstoUniformlyOn.mono ball_subset_closedBall) k).comp
    tendsto_finset_range
  apply stable (g := fun n => jet (finiteProd S n) k) hl k
  intro m hm
  have he : finiteProd S (m+1) = finiteProd S m + finiteProd S m * D S m := by
    funext z; simp [finiteProd,Finset.prod_range_succ,mul_add]
  have hp : Differentiable ℂ (finiteProd S m) := hd _
  rw [he,jet,iteratedDeriv_add (Jet.smooth hp).contDiffAt
    (Jet.smooth (hp.mul (d_diff S m))).contDiffAt]
  exact add_eq_left.mpr (Jet.mul_vanish hp (d_diff _ _) (fun j hj => factor_jet S m j (hj.trans hm)))

end Plane.Interpolation
