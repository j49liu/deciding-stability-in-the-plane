import Plane.GerkoStatement
import Plane.PoleRaysFlow

/-! # Real coordinate polynomials for the unscaled planar vector field -/

noncomputable section
namespace Plane.Evolution.PolynomialChart
open MvPolynomial Finset

/-- One real component, with no restriction on its leading coefficients. -/
def componentPoly (d : ℕ) (c : ℕ → ℕ → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ j ∈ Icc 1 d, ∑ i ∈ range (j+1), X 0 ^ i * X 1 ^ (j-i) * C (c j i)

theorem component_degree (d : ℕ) (c : ℕ → ℕ → ℝ) :
    (componentPoly d c).totalDegree ≤ d := by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro j hj
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i hi
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero]
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)).trans
  rw [totalDegree_X,totalDegree_X,Nat.mul_one,Nat.mul_one,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  exact (mem_Icc.mp hj).2

theorem component_eval (d : ℕ) (C : ℕ → ℕ → ℂ) (z : ℂ) :
    (raw d C z).re = eval ![z.re,z.im] (componentPoly d fun j i => (C j i).re) ∧
    (raw d C z).im = eval ![z.re,z.im] (componentPoly d fun j i => (C j i).im) := by
  simp only [raw,forms,Complex.re_sum,Complex.im_sum,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,componentPoly,eval_sum,eval_mul,map_pow,eval_X,eval_C]
  constructor <;> rfl

theorem raw_polynomials (d : ℕ) (C : ℕ → ℕ → ℂ) :
    ∃ P Q : MvPolynomial (Fin 2) ℝ, ∀ z : ℂ,
      (raw d C z).re = eval ![z.re,z.im] P ∧
      (raw d C z).im = eval ![z.re,z.im] Q :=
  ⟨_,_,component_eval d C⟩

theorem cycles_finite (h : Hilbert16.ODE.Uniform) (P Q : MvPolynomial (Fin 2) ℝ) :
    {S | Hilbert16.ODE.LimitCycle P Q S}.Finite := by
  obtain ⟨_,hb⟩ := h (max 1 (max P.totalDegree Q.totalDegree)) (le_max_left ..)
  exact Set.finite_of_encard_le_coe (hb P Q
    ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..)))

/-- The same bound works simultaneously for every coefficient array of
degree at most d, including arrays with vanishing highest homogeneous part. -/
theorem raw_cycle_bound (h : Hilbert16.ODE.Uniform) (d : ℕ) :
    ∃ B : ℕ, ∀ C : ℕ → ℕ → ℂ,
      {S | Hilbert16.ODE.LimitCycle (componentPoly d fun j i => (C j i).re)
        (componentPoly d fun j i => (C j i).im) S}.encard ≤ B := by
  obtain ⟨B,hB⟩ := h (max d 1) (le_max_right ..)
  exact ⟨B,fun _ => hB _ _ ((component_degree d _).trans (le_max_left ..))
    ((component_degree d _).trans (le_max_left ..))⟩

end Plane.Evolution.PolynomialChart
