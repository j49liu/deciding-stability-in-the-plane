import Plane.FocalRecursion

/-! # Finite Taylor estimates for a formal Lyapunov function -/
noncomputable section
namespace Plane.Focal
open Complex Asymptotics Finset Filter Topology

variable {α : Type} {A : Subalgebra ℚ (α → ℝ)} {F : ℕ → Vector α}
    {V : ℕ → Scalar α} {c : ℕ → α → ℝ} {H : Scalar α} {a : α}
    {f : ℂ → ℂ} {n k : ℕ}

theorem Form.bound (h : Form A n H) (a : α) :
    H a =O[𝓝 0] (fun z : ℂ => ‖z‖^n) := by
  induction h with
  | zero => exact isBigO_zero _ _
  | @term c hc i j =>
    apply IsBigO.of_bound |c a|
    filter_upwards with z
    simp only [scale,mon,Real.norm_eq_abs,abs_mul,abs_pow,abs_norm,pow_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm _) _)
        (pow_le_pow_left₀ (abs_nonneg _) (abs_im_le_norm _) _)
        (by positivity) (by positivity)) (abs_nonneg _)
  | add _ _ ih ig => exact ih.add ig

theorem Form.const (A : Subalgebra ℚ (α → ℝ)) (i : ℕ) :
    Form A 0 (fun _ _ => (i:ℝ)) := by
  have h := term (natural A i) 0 0
  simpa [show scale (fun _ : α => (i:ℝ)) (mon 0 0) = fun _ _ => (i:ℝ) by
    funext a z; simp [mon,scale]] using h

private theorem Field.one (A : Subalgebra ℚ (α → ℝ)) :
    Field A 0 (fun _ _ => 1) := by
  simp only [Field,one_re,one_im]
  exact ⟨by simpa using Form.const A 1,by simpa using Form.const A 0⟩

private theorem Field.I (A : Subalgebra ℚ (α → ℝ)) :
    Field A 0 (fun _ _ => I) := by
  simp only [Field,I_re,I_im]
  exact ⟨by simpa using Form.const A 0,by simpa using Form.const A 1⟩

theorem Form.deriv_bound (h : Form A n H) (a : α)
    (hf : f =O[𝓝 0] (fun z : ℂ => ‖z‖^k)) :
    (fun z => fderiv ℝ (H a) z (f z)) =O[𝓝 0] (fun z : ℂ => ‖z‖^(n-1+k)) := by
  have hre : (fun z => (f z).re) =O[𝓝 0] (fun z : ℂ => ‖z‖^k) :=
    (isBigO_of_le _ (fun z => abs_re_le_norm (f z))).trans hf
  have him : (fun z => (f z).im) =O[𝓝 0] (fun z : ℂ => ‖z‖^k) :=
    (isBigO_of_le _ (fun z => abs_im_le_norm (f z))).trans hf
  have hu := ((h.lie (Field.one A)).bound a).mul hre
  have hv := ((h.lie (Field.I A)).bound a).mul him
  refine (hu.add hv).congr (fun z => ?_) (fun z => by simp [pow_add])
  have he : f z = (f z).re • (1:ℂ) + (f z).im • I := by simp
  conv_rhs => rw [he]
  simp only [Lie,map_add,map_smul,smul_eq_mul]
  ring

private theorem triangle (n : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), g i j =
      ∑ k ∈ range (n+1), ∑ i ∈ range (k+1), g i (k-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (fun k => ∑ i ∈ range (k+1), g i (k-i)),
      ← ih,sum_range_succ (fun i => g i (n+1-i))]
    simp only [tsub_self,zero_add,sum_range_one]
    rw [← add_assoc,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show (n+1-i)+1 = n-i+1+1 by omega,sum_range_succ,show n-i+1 = n+1-i by omega]

/-- Vector Taylor remainder, with the linear jet at index zero. -/
def Taylor (F : ℕ → Vector α) (a : α) (f : ℂ → ℂ) : Prop :=
  ∀ n : ℕ, (fun z => f z - ∑ i ∈ range (n+1), F i a z) =O[𝓝 0]
    (fun z => ‖z‖^(n+2))

def partialSum (V : ℕ → Scalar α) (n : ℕ) (a : α) (z : ℂ) :=
  ∑ i ∈ range (n+1), V i a z

theorem Recursion.diff (h : Recursion A F V c) (n : ℕ) (a : α) (z : ℂ) :
    DifferentiableAt ℝ (partialSum V n a) z :=
  DifferentiableAt.fun_sum fun i _ => (h.form i).diff _ _

theorem Recursion.diagonal (h : Recursion A F V c) (a : α) (k : ℕ) (z : ℂ) :
    ∑ i ∈ range (k+1), Lie (V i) (F (k-i)) a z = c k a * ‖z‖^(k+2) := by
  have he := congrFun (congrFun (h.identity k) a) z
  simp only [Finset.sum_apply,scale,radial] at he
  rw [he]
  rcases Nat.even_or_odd k with ⟨m,hm⟩|hk
  · rw [show 2*((k+2)/2) = k+2 by omega]
  · simp [h.odd k hk]

theorem Recursion.estimate (h : Recursion A F V c) (hf : Taylor F a f) (n : ℕ) :
    (fun z => fderiv ℝ (partialSum V n a) z (f z) -
        ∑ i ∈ range (n+1), c i a * ‖z‖^(i+2)) =O[𝓝 0]
      (fun z => ‖z‖^(n+3)) := by
  let R (i : ℕ) (z : ℂ) := fderiv ℝ (V i a) z (f z - ∑ j ∈ range (n-i+1), F j a z)
  have hb (i : ℕ) (hi : i ∈ range (n+1)) :
      R i =O[𝓝 0] (fun z => ‖z‖^(n+3)) := by
    have := mem_range.mp hi
    simpa only [show i+2-1+(n-i+2) = n+3 by omega] using
      (h.form i).deriv_bound a (hf (n-i))
  refine (IsBigO.sum hb).congr (fun z => ?_) (fun _ => rfl)
  unfold partialSum
  simp only [R,Finset.sum_apply,map_sub,map_sum,sum_sub_distrib,
    fderiv_fun_sum (fun i _ => (h.form i).diff a z),_root_.sum_apply]
  congr 1
  refine (triangle n (fun i j => Lie (V i) (F j) a z)).trans ?_
  exact sum_congr rfl fun k _ => h.diagonal a k z

end Plane.Focal
