import Plane.JetProgram

/-!
# Gaussian modification of the one-circle profile

The extra factor at index e is exp(-100 (2^e s)^2). Its exponent
vanishes at zero, so all Taylor coefficients remain rational.
-/
noncomputable section
namespace Plane.Interpolation.Uniform
open Plane.Jet Majorant Plane.Return.Tail
variable {R : ℕ → ℕ → Prop} (w : Schedule R)

def damped (e : ℕ) (z : ℂ) :=
  Complex.exp (-100 * (2^e * z)^2) * extension w e z

def radial (e : ℕ) (s : ℝ) :=
  Real.exp (-100 * (2^e * s)^2) * profile w e s

theorem real (e : ℕ) (s : ℝ) : (radial w e s : ℂ) = damped w e s := by
  simp [radial,damped,extends_real]

theorem data : Known (damped w) := by
  have hc : Known (fun _ : ℕ => fun _ : ℂ => (-100:ℂ)) := by
    simpa using (Known.const (Exact.nat (Primrec.const (α := ℕ) 100))).neg
  have hz : Known (fun e : ℕ => fun z : ℂ => (2^e*z)^2) := by
    have hs : Exact (fun e : ℕ => (2:ℂ)^e) := by simpa using Exact.nat power_two
    exact (Known.mono (.const 2)).scale hs
  exact ((hc.mul hz).exp (by simp)).mul (profile_data w)

theorem entire (e : ℕ) : Differentiable ℂ (damped w e) := (data w).entire e

theorem regular (e : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (radial w e) := by
  have hp : ContDiff ℝ n (profile w e) := smooth w e
  unfold radial
  fun_prop

@[simp] theorem at_zero (e : ℕ) : radial w e 0 = 1 := by simp [radial]

theorem nonneg (e : ℕ) (s : ℝ) : 0 ≤ radial w e s :=
  mul_nonneg (Real.exp_pos _).le (positive w e s)

theorem zero_iff (e : ℕ) {s : ℝ} (hs : 0 < s) :
    radial w e s = 0 ↔ ∃ n : ℕ, s = 2*(n:ℝ)+1 ∧ ¬ R e n := by
  simp only [radial,mul_eq_zero,(Real.exp_pos _).ne',false_or,zeros w e hs]

def size (e n : ℕ) := 100 * (2^e*n)^2 + profileSize e n

theorem size_pr : Primrec₂ size := by
  have h : Primrec (fun z : ℕ × ℕ => 2^z.1*z.2) :=
    Primrec.nat_mul.comp ((pow_pr 2).comp .fst) .snd
  simp only [Primrec₂,size,sq]
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 100)
    (Primrec.nat_mul.comp h h)) (profileSize_pr.comp .fst .snd)

theorem disk (e n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ n) :
    ‖damped w e z‖ ≤ Real.exp (size e n) := by
  unfold damped size
  rw [norm_mul,Nat.cast_add,Real.exp_add]
  apply mul_le_mul _ (extension_le w e hz) (norm_nonneg _) (Real.exp_pos _).le
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul,norm_neg,norm_pow,norm_mul,norm_pow]
  push_cast
  simp only [Complex.norm_ofNat]
  gcongr

def order (a : ℕ × ℕ × ℕ) := cutoff (2*size a.1 (2*(a.2.1+1))) a.2.2

theorem order_pr : Primrec order :=
  cutoff_pr.comp (Primrec.nat_mul.comp (.const 2)
    (size_pr.comp .fst (Primrec.nat_mul.comp (.const 2)
      (Primrec.succ.comp (Primrec.fst.comp .snd))))) (Primrec.snd.comp .snd)

theorem program : TaylorData (damped w) :=
  ⟨entire w,(data w).coeff,order,order_pr,fun e n _ _ h =>
    tail_of_exp (q := size e (2*(n+1))) (entire w e) (fun _ hz => disk w _ _ hz) h⟩

end Plane.Interpolation.Uniform
