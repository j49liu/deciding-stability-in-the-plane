import Plane.UniformBounds
import Plane.LocalProgram
import Plane.Complete
import Plane.CrossCircle

/-! # A single global Lipschitz constant for the modified fields -/
noncomputable section
namespace Plane.Interpolation.Uniform
open Plane.Radial Plane.ODE

theorem jacobian {A : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (ha : ContDiff ℝ 1 A)
    (hb : ∀ s : ℝ, 0 ≤ s → ‖A s‖ ≤ M ∧ ‖deriv A s‖ * s ≤ M) (z : ℂ) :
    ‖fderiv ℝ (field A) z‖ ≤ 3*M+1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  let p := fun t : ℝ => z + t • u
  have hp : p 0 = z := by simp [p]
  have hl : HasDerivAt p u 0 := by
    simpa [p] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z
  have h := ((ha.differentiable one_ne_zero _).hasDerivAt.comp 0 hl.norm_sq).ofReal_comp
  have he := (((Radial.regular ha).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    0 hl).unique ((h.add_const Complex.I).mul hl)
  simp only [Function.comp_def,hp] at he
  rw [he]
  obtain ⟨h₁,h₂⟩ := hb _ (sq_nonneg ‖z‖)
  have hs : ‖(A (‖z‖^2):ℂ) + Complex.I‖ ≤ M+1 :=
    (norm_add_le ..).trans (by rw [Complex.norm_real,Complex.norm_I]; gcongr)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,norm_mul,norm_mul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ ‖deriv A (‖z‖^2)‖ * (2*(‖z‖*‖u‖))*‖z‖ + (M+1)*‖u‖ := by
      gcongr
      exact norm_inner_le_norm _ _
    _ = (2*(‖deriv A (‖z‖^2)‖ * ‖z‖^2) + (M+1))*‖u‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

variable {R : ℕ → ℕ → Prop} (w : Schedule R) (e : ℕ)

def vector := field (-radial w e)

/-- A natural number, independent of the index and of the enumeration. -/
def common : ℕ := 3*4^400+1

theorem bound (s : ℝ) (hs : 0 ≤ s) :
    ‖(-radial w e) s‖ ≤ Real.exp 400 ∧ ‖deriv (-radial w e) s‖ * s ≤ Real.exp 400 := by
  have h := ((regular w e (n := 1)).differentiable one_ne_zero s).hasDerivAt.neg.deriv
  rw [h,Pi.neg_apply,norm_neg,norm_neg]
  exact estimate w e hs

theorem lipschitz : LipschitzWith (common : NNReal) (vector w e) := by
  have ha : ContDiff ℝ 1 (-radial w e) := (regular w e).neg
  apply lipschitzWith_of_nnnorm_fderiv_le ((Radial.regular ha).differentiable one_ne_zero)
  intro z
  apply NNReal.coe_le_coe.mp
  refine (jacobian (Real.exp_pos 400).le ha (bound w e) z).trans ?_
  rw [common,NNReal.coe_natCast]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,Nat.cast_one]
  have h : Real.exp 400 ≤ (4:ℝ)^400 := by simpa only [Nat.cast_ofNat] using Majorant.exp_nat 400
  gcongr

theorem linear : HasFDerivAt (vector w e)
    (((-1:ℂ)+Complex.I) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  simpa only [vector,Pi.neg_apply,at_zero,Complex.ofReal_neg,Complex.ofReal_one] using
    Radial.linear (A := -radial w e) (regular w e).neg

theorem complete (z : ℂ) :
    ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => vector w e) :=
  Radial.global (A := -radial w e) (regular w e).neg (fun s hs => (bound w e s hs).1) z

theorem sole (z : ℂ) : vector w e z = 0 ↔ z = 0 := Radial.sole _ _

theorem bounded : Cross.Bounded (-radial w e) :=
  ⟨Real.exp 400,fun s hs => by rw [← Real.norm_eq_abs]; exact (bound w e s hs).1⟩

theorem returns {z : ℂ} (hz : z ≠ 0) :
    Cross.Returns (-radial w e) z ↔ ∃ n : ℕ, ‖z‖^2 = 2*(n:ℝ)+1 ∧ ¬ R e n := by
  rw [Cross.returns_iff (A := -radial w e) (regular w e).neg (bounded w e) hz,Pi.neg_apply,neg_eq_zero]
  exact zero_iff w e (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))

theorem gas : GAS (vector w e) ↔ ∀ n, R e n := by
  rw [vector,global_attract (A := -radial w e) (regular w e).neg]
  constructor
  · intro h n
    by_contra hn
    have hx : 0 < 2*(n:ℝ)+1 := by positivity
    exact (neg_neg_iff_pos.mp (h _ hx)).ne' ((zero_iff w e hx).mpr ⟨n,rfl,hn⟩)
  · intro h x hx
    apply neg_neg_of_pos
    refine lt_of_le_of_ne (nonneg w e x) ?_
    intro hh
    obtain ⟨n,_,hn⟩ := (zero_iff w e hx).mp hh.symm
    exact hn (h n)

end Plane.Interpolation.Uniform
