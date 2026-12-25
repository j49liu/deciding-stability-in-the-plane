import Plane.CrossFlat
import Plane.CrossSyntax
import Plane.CrossData

/-! # Entire crossing formulas and polynomial bounds of all orders -/
noncomputable section
namespace Plane.Cross
open Real

inductive Regular : (ℕ → ℝ → ℝ) → Prop where
  | const (z : ℤ) : Regular (fun _ _ => (z:ℝ))
  | param : Regular (fun e _ => (e:ℝ))
  | var : Regular (fun _ x => x)
  | add {f g} (hf : Regular f) (hg : Regular g) : Regular (fun e x => f e x + g e x)
  | mul {f g} (hf : Regular f) (hg : Regular g) : Regular (fun e x => f e x * g e x)
  | sin {f} (h : Regular f) : Regular (fun e x => sin (f e x))
  | cos {f} (h : Regular f) : Regular (fun e x => cos (f e x))
  | pulse {f} (j : ℕ) (h : Regular f) : Regular (fun e x => pulse j (f e x))

namespace Regular
variable {f g : ℕ → ℝ → ℝ}

theorem nat (k : ℕ) : Regular (fun _ _ => (k:ℝ)) := by simpa using const k

theorem neg (h : Regular f) : Regular (fun e x => - f e x) := by
  simpa using (const (-1)).mul h

theorem sub (hf : Regular f) (hg : Regular g) : Regular (fun e x => f e x - g e x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Regular f) (n : ℕ) : Regular (fun e x => f e x ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem of_ring {ι : Type} {Q : ℕ → (ι → ℝ) → ℝ} (h : Scalar.SineRing Q)
    {u : ι → ℕ → ℝ → ℝ} (hu : ∀ i, Regular (u i)) :
    Regular (fun e x => Q e (fun i => u i e x)) := by
  induction h with
  | const => exact const _
  | param => exact param
  | coord i => exact hu i
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | sin _ ih => exact ih.sin

theorem inv_amp (h : Regular f) (e : ℕ) : Amplitude (fun x => f e x⁻¹) := by
  induction h with
  | const | param => exact .const _
  | var => exact .recip
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | sin _ h => exact h.sin
  | cos _ h => exact h.cos
  | pulse j _ h => exact h.pulse j

theorem entire (h : Regular f) (e : ℕ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x : ℝ, F x = f e x := by
  induction h with
  | const z => exact ⟨_,differentiable_const ((z : ℝ) : ℂ),fun _ => rfl⟩
  | param => exact ⟨_,differentiable_const ((e : ℝ) : ℂ),fun _ => rfl⟩
  | var => exact ⟨_,differentiable_id,fun _ => rfl⟩
  | add _ _ h k =>
    obtain ⟨F,hF,hf⟩ := h
    obtain ⟨G,hG,hg⟩ := k
    exact ⟨_,hF.add hG,fun x => by simp [hf,hg]⟩
  | mul _ _ h k =>
    obtain ⟨F,hF,hf⟩ := h
    obtain ⟨G,hG,hg⟩ := k
    exact ⟨_,hF.mul hG,fun x => by simp [hf,hg]⟩
  | sin _ h =>
    obtain ⟨F,hF,hf⟩ := h
    exact ⟨_,hF.csin,fun x => by simp [hf]⟩
  | cos _ h =>
    obtain ⟨F,hF,hf⟩ := h
    exact ⟨_,hF.ccos,fun x => by simp [hf]⟩
  | pulse j _ h =>
    obtain ⟨F,hF,hf⟩ := h
    exact ⟨fun x => Complex.exp (1+j*F x-Complex.exp (F x)),by fun_prop,
      fun x => by simp [hf,Cross.pulse]⟩

theorem smooth (h : Regular f) (e : ℕ) : ContDiff ℝ ⊤ (f e) := by
  induction h with
  | const | param | var => fun_prop
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | sin _ h => exact h.sin
  | cos _ h => exact h.cos
  | pulse _ _ h => unfold Cross.pulse; fun_prop

theorem derivative (h : Regular f) : Regular (fun e => deriv (f e)) := by
  have hd {f : ℕ → ℝ → ℝ} (h : Regular f) (e : ℕ) (x : ℝ) :=
    ((h.smooth e).differentiable (by simp) x).hasDerivAt
  induction h with
  | const | param => simpa using const 0
  | var => simpa using const 1
  | @add f g hf hg h k =>
    exact (show (fun e => deriv (fun x => f e x + g e x)) =
      (fun e x => deriv (f e) x + deriv (g e) x) from
      funext fun e => funext fun x => ((hd hf e x).add (hd hg e x)).deriv).symm ▸ h.add k
  | @mul f g hf hg h k =>
    have he : (fun e => deriv (fun x => f e x * g e x)) =
        (fun e x => deriv (f e) x * g e x + f e x * deriv (g e) x) :=
      funext fun e => funext fun x => ((hd hf e x).mul (hd hg e x)).deriv
    rw [he]
    exact (h.mul hg).add (hf.mul k)
  | @sin f hf h =>
    have he : (fun e => deriv (fun x => Real.sin (f e x))) =
        (fun e x => Real.cos (f e x) * deriv (f e) x) :=
      funext fun e => funext fun x => (hd hf e x).sin.deriv
    rw [he]
    exact hf.cos.mul h
  | @cos f hf h =>
    have he : (fun e => deriv (fun x => Real.cos (f e x))) =
        (fun e x => -Real.sin (f e x) * deriv (f e) x) :=
      funext fun e => funext fun x => (hd hf e x).cos.deriv
    rw [he]
    exact hf.sin.neg.mul h
  | @pulse f j hf h =>
    have he : (fun e => deriv (fun x => Cross.pulse j (f e x))) =
        (fun e x => (j*Cross.pulse j (f e x)-Cross.pulse (j+1) (f e x))*deriv (f e) x) :=
      funext fun e => funext fun x => (pulse_deriv (hd hf e x) j).deriv
    rw [he]
    exact (((nat j).mul (hf.pulse j)).sub (hf.pulse (j+1))).mul h

theorem iterate (h : Regular f) (n : ℕ) : Regular (fun e => iteratedDeriv n (f e)) := by
  induction n with
  | zero => simpa
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.derivative

theorem growth (h : Regular f) :
    ∃ d : ℕ, ∀ e, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f e x| ≤ C * (1+|x|)^d := by
  induction h with
  | const z => exact ⟨0,fun _ => ⟨abs (z:ℝ)+1,by positivity,fun _ => by simp⟩⟩
  | param => exact ⟨0,fun e => ⟨(e:ℝ)+1,by positivity,fun _ => by simp⟩⟩
  | var => exact ⟨1,fun _ => ⟨1,one_pos,fun _ => by simp⟩⟩
  | add _ _ h k =>
    obtain ⟨d,h⟩ := h
    obtain ⟨m,k⟩ := k
    refine ⟨d+m,fun e => ?_⟩
    obtain ⟨C,hC,h⟩ := h e
    obtain ⟨B,hB,k⟩ := k e
    refine ⟨C+B,by positivity,fun x => ?_⟩
    have ht : 1 ≤ 1+|x| := le_add_of_nonneg_right (abs_nonneg _)
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hC.le))
      ((k x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hB.le)))
  | mul _ _ h k =>
    obtain ⟨d,h⟩ := h
    obtain ⟨m,k⟩ := k
    refine ⟨d+m,fun e => ?_⟩
    obtain ⟨C,hC,h⟩ := h e
    obtain ⟨B,hB,k⟩ := k e
    refine ⟨C*B,by positivity,fun x => ?_⟩
    rw [abs_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul (h x) (k x) (abs_nonneg _) (by positivity)
  | sin => exact ⟨0,fun _ => ⟨1,one_pos,fun _ => by simpa using abs_sin_le_one _⟩⟩
  | cos => exact ⟨0,fun _ => ⟨1,one_pos,fun _ => by simpa using abs_cos_le_one _⟩⟩
  | pulse j => exact ⟨0,fun _ => ⟨_,Real.exp_pos _,fun _ => by simpa using pulse_bound j _⟩⟩

end Regular
end Plane.Cross
