import Plane.GrowthRoots

/-!
# An analytic equation for the critical values

On the critical locus of p(x,y), the vector (1,y,…,y^(m-1)) is an
eigenvector of the companion matrix of y p_y / m with eigenvalue y.
Substitution into p gives a matrix with eigenvalue p(x,y). Its
characteristic equation is regular in the value variable.
-/
noncomputable section
namespace Plane.Growth
open Set Filter Topology Matrix

variable {m : ℕ} {c : ℝ → Fin m → ℝ}

def shift (c : ℝ → Fin m → ℝ) (x : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    if h : i.val+1 < m then (if (⟨i.val+1,h⟩ : Fin m) = j then 1 else 0)
    else -(m:ℝ)⁻¹ * (c x j * j.val)

def critical (c : ℝ → Fin m → ℝ) (x : ℝ) :=
  shift c x ^ m + ∑ i : Fin m, (c x i) • shift c x ^ i.val

def equation (c : ℝ → Fin m → ℝ) (z : ℝ × ℝ) :=
  (Matrix.scalar (Fin m) z.2 - critical c z.1).det

def powers (m : ℕ) (y : ℝ) (i : Fin m) := y^i.val

theorem shift_eigen {x y : ℝ}
    (h : (m:ℝ)*y^m + ∑ i : Fin m, (c x i*i.val)*y^i.val = 0) :
    shift c x *ᵥ powers m y = y • powers m y := by
  ext i
  simp only [mulVec,dotProduct,shift,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,powers]
  by_cases hi : i.val+1 < m
  · simp [hi,ite_mul,Finset.sum_ite_eq,pow_succ']
  · have heq : m = i.val + 1 := by omega
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    simp only [dite_eq_right hi,mul_assoc (-(m:ℝ)⁻¹),← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right h,neg_mul_neg,inv_mul_cancel_left₀ hm]
    exact (congrArg (fun k : ℕ => y^k) heq).trans (pow_succ' ..)

private theorem matrix_power {A : Matrix (Fin m) (Fin m) ℝ} {v : Fin m → ℝ} {y : ℝ}
    (h : A *ᵥ v = y • v) (n : ℕ) : (A^n) *ᵥ v = y^n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,h,smul_smul,pow_succ]

theorem equation_zero {x y : ℝ} (hm : 0 < m)
    (h : (m:ℝ)*y^m + ∑ i : Fin m, (c x i*i.val)*y^i.val = 0) :
    equation c (x,monic c x y) = 0 := by
  have h₁ := shift_eigen h
  have hh : critical c x *ᵥ powers m y = (monic c x y) • powers m y := by
    rw [critical,add_mulVec,sum_mulVec,monic,add_smul,Finset.sum_smul]
    simp only [smul_mulVec,matrix_power h₁,smul_smul]
  have h₂ : (Matrix.scalar (Fin m) (monic c x y) - critical c x) *ᵥ powers m y = 0 := by
    rw [sub_mulVec,hh,sub_eq_zero]
    ext i
    simp [Matrix.scalar_apply,mulVec,dotProduct,diagonal_apply,ite_mul]
  by_contra hn
  have h₃ := Matrix.eq_zero_of_mulVec_eq_zero hn h₂
  simpa [powers] using congrFun h₃ (⟨0,hm⟩ : Fin m)

private theorem shift_analytic (hc : Coefficients c) (i j : Fin m) :
    AnalyticAt ℝ (fun x => shift c x i j) 0 := by
  unfold shift
  simp only [Matrix.of_apply]
  by_cases h : i.val+1 < m
  · simp only [dite_eq_left h]
    exact analyticAt_const
  · simp only [dite_eq_right h]
    exact analyticAt_const.mul ((hc _).mul analyticAt_const)

private theorem power_analytic (hc : Coefficients c) (n : ℕ) (i j : Fin m) :
    AnalyticAt ℝ (fun x => (shift c x ^ n) i j) 0 := by
  induction n generalizing i j with
  | zero => simp only [pow_zero]; exact analyticAt_const
  | succ n ih =>
    simp only [pow_succ,Matrix.mul_apply]
    exact Finset.univ.analyticAt_fun_sum fun k _ => (ih i k).mul (shift_analytic hc k j)

theorem equation_analytic (hc : Coefficients c) :
    AnalyticAt ℝ (equation c) (0,0) := by
  have h (i j : Fin m) : AnalyticAt ℝ (fun x => critical c x i j) 0 := by
    simp only [critical,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact (power_analytic hc m i j).add (Finset.univ.analyticAt_fun_sum fun k _ =>
      (hc k).mul (power_analytic hc _ i j))
  have h' (i j : Fin m) : AnalyticAt ℝ
      (fun z : ℝ × ℝ => (Matrix.scalar (Fin m) z.2 - critical c z.1) i j) (0,0) := by
    simp only [Matrix.sub_apply,Matrix.scalar_apply,diagonal_apply]
    refine AnalyticAt.sub ?_ ((h i j).comp_of_eq analyticAt_fst rfl)
    by_cases he : i = j
    · simp only [ite_eq_left he]
      exact analyticAt_snd
    · simp only [ite_eq_right he]
      exact analyticAt_const
  unfold equation
  simp only [Matrix.det_apply']
  refine Finset.univ.analyticAt_fun_sum fun σ _ => analyticAt_const.mul ?_
  exact Finset.univ.analyticAt_fun_prod fun i _ => h' _ _

theorem equation_regular (c : ℝ → Fin m → ℝ) :
    ¬ (fun w : ℝ => equation c (0,w)) =ᶠ[𝓝 0] 0 := by
  intro h
  obtain ⟨r,hr,hq⟩ := Metric.eventually_nhds_iff.mp h
  have hfin := Polynomial.finite_setOfPred_isRoot (critical c 0).charpoly_monic.ne_zero
  refine Set.Ioo_infinite hr (hfin.subset ?_)
  intro w hw
  change (critical c 0).charpoly.eval w = 0
  rw [Matrix.eval_charpoly]
  exact hq (by rw [Real.dist_eq,sub_zero,abs_of_pos hw.1]; exact hw.2)

end Plane.Growth
