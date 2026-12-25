import Plane.SeriesOracleBlocks
import Plane.SeriesOraclePlane

/-! # Both coordinates of the Cartesian Taylor series, including the rotation -/
noncomputable section
namespace Plane.Euler.Net.Series
open Plane.Jet Plane.Binomial Finset Filter

def coeffs (f : Fn) (p : Pair) : Pt :=
  ![(xy f p.1 p.2).re - (if p = (0,1) then 1 else 0),
    (xy f p.2 p.1).re + (if p = (1,0) then 1 else 0)]

variable {a : ℝ → ℝ} {f : Fn}

private theorem coord_sum (hf : Differentiable ℂ f)
    (ht : ∀ R, ∃ N, Binomial.Tail f R 1 N) (he : ∀ s : ℝ, (a s : ℂ) = f s)
    (x y : ℝ) : HasSum (fun p : Pair => (x^p.1*y^p.2) * (xy f p.1 p.2).re)
      (a (x^2+y^2)*x) := by
  have h := Complex.hasSum_re (hasSum_atom hf ht x y)
  have hv : (x:ℂ)^2+y^2 = ((x^2+y^2:ℝ):ℂ) := by push_cast; rfl
  rw [hv,← he] at h
  simpa only [atom,← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_mul,add_zero,mul_comm,mul_left_comm,mul_assoc]
    using h

private theorem join {g : Pair → Pt} {v : Pt}
    (h₀ : HasSum (fun p => g p 0) (v 0)) (h₁ : HasSum (fun p => g p 1) (v 1)) :
    HasSum g v := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · simpa only [HasSum,Finset.sum_apply] using! h₀
  · simpa only [HasSum,Finset.sum_apply] using! h₁

theorem cart_expands (hf : Differentiable ℂ f)
    (ht : ∀ R, ∃ N, Binomial.Tail f R 1 N) (he : ∀ s : ℝ, (a s : ℂ) = f s)
    (x : Pt) : HasSum (fun k : Pair => (x 0^k.1*x 1^k.2) • coeffs f k) (cart a x) := by
  have h₀ := (coord_sum hf ht he (x 0) (x 1)).sub (hasSum_ite_eq (0,1) (x 1))
  have h₁ := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr
    (coord_sum hf ht he (x 1) (x 0))).add (hasSum_ite_eq (1,0) (x 0))
  rw [add_comm (x 1^2) (x 0^2)] at h₁
  apply join
  · convert! h₀ using 1
    funext p
    simp only [Pi.smul_apply,smul_eq_mul,coeffs,Matrix.cons_val_zero,mul_sub]
    by_cases h : p = (0,1) <;> simp [h]
  · convert! h₁ using 1
    funext p
    simp only [Pi.smul_apply,smul_eq_mul,coeffs,Matrix.cons_val_one,
      Function.comp_apply,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap]
    by_cases h : p = (1,0) <;> simp [h,mul_comm]
    ring

theorem cart_tail {R d N : ℕ} (ht : Binomial.Tail f R (d+1) N) :
    AbsoluteTail (coeffs f) R d (2*(N+1)) := by
  intro s hs
  let g (p : Pair) := (R:ℝ)^(p.1+p.2)*|(xy f p.1 p.2).re|
  have h₀ : ∑ p ∈ s, g p ≤ (1:ℝ)/2^(d+1) :=
    atom_tail ht s (fun p hp => by have := hs _ hp; omega)
  have h₁ := atom_tail ht (s.image Prod.swap) (by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simp only [Prod.fst_swap,Prod.snd_swap]
    have := hs q hq
    omega)
  rw [sum_image Prod.swap_injective.injOn] at h₁
  refine (sum_le_sum (g := fun p => g p + g p.swap) ?_).trans ?_
  · intro p hp
    have he := hs p hp
    have hne : p ≠ (0,1) := by rintro rfl; simp at he; omega
    have hne' : p ≠ (1,0) := by rintro rfl; simp at he; omega
    simp only [g,Prod.fst_swap,Prod.snd_swap,norm_point,coeffs,Matrix.cons_val_zero,
      Matrix.cons_val_one,ite_eq_right hne,ite_eq_right hne',add_zero,sub_zero,
      add_comm p.2 p.1,← mul_add]
    exact mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
      (by positivity)
  · rw [sum_add_distrib]
    refine (add_le_add h₀ h₁).trans_eq ?_
    rw [pow_succ]
    field_simp
    ring

end Plane.Euler.Net.Series
