import Plane.ApproxTube
import Plane.CrossRadial

/-! # Holomorphic control of height formulas on shrinking tubes -/
noncomputable section
namespace Plane.Approx.Tube
open Euler.Net Tame Metric

variable {D : ℕ → Set Pt} {t f : ℕ → Pt → ℝ}

private theorem mapped (hw : Weight D t) (hf : Tube D t f)
    (a : ℝ → ℝ) (A : ℂ → ℂ) (hA : ∀ x : ℝ, A x = a x)
    (ha : ∀ w, AnalyticAt ℂ A w) (L : ℝ)
    (hb : ∀ e, ∀ p ∈ D e, ‖A (f e p)‖ ≤ L ∧
      ∀ z ∈ ball (f e p : ℂ) 1, ‖deriv A z‖ ≤ L) :
    Tube D t (fun e p => a (f e p)) := by
  obtain ⟨F,hF,k,hk⟩ := hf
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt L (by norm_num : (1:ℝ) < 2)
  refine ⟨fun e z => A (F e z),fun e p => by simp only [hF,hA],k+n,?_⟩
  intro c hc
  have h₂ := hw.large c hc
  have h₁ := one_le_two.trans h₂
  have h₀ := zero_lt_one.trans_le h₁
  have hB := hn.le.trans (pow_le_pow_left₀ (by norm_num) h₂ n)
  have he : F c.1 (insert c) = (f c.1 c.2.2 : ℂ) := hF _ _
  obtain ⟨hv,hd⟩ := hb c.1 c.2.2 hc.1
  rw [← he] at hv hd
  refine ⟨hv.trans (hB.trans (pow_le_pow_right₀ h₁ (by omega))),fun w h => ?_⟩
  have h' : ‖w - insert c‖ < (scale t c ^ k)⁻¹ :=
    h.trans_le (inv_anti₀ (by positivity) (pow_le_pow_right₀ h₁ (by omega)))
  obtain ⟨hg,hh⟩ := (hk c hc).2 _ h'
  have hs : F c.1 w ∈ ball (F c.1 (insert c)) 1 := by
    rw [mem_ball,dist_eq_norm]
    apply hh.trans_lt
    rw [mul_comm,← lt_div_iff₀ (by positivity : 0 < scale t c ^ k),one_div]
    exact h'
  refine ⟨(ha _).comp hg,?_⟩
  apply (Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (ha z).differentiableAt) hd (convex_ball _ _)
    (mem_ball_self zero_lt_one) hs).trans
  rw [pow_add,mul_comm (scale t c ^ k),mul_assoc]
  exact mul_le_mul hB hh (norm_nonneg _) (by positivity)

theorem exp_le (hw : Weight D t) (hf : Tube D t f) {C : ℝ}
    (hle : ∀ e, ∀ p ∈ D e, f e p ≤ C) : Tube D t (fun e p => Real.exp (f e p)) := by
  refine mapped hw hf _ Complex.exp (fun _ => by simp) (fun _ => analyticAt_id.cexp)
    (Real.exp (C+1)) ?_
  intro e p hp
  constructor
  · rw [Complex.norm_exp,Complex.ofReal_re,Real.exp_le_exp]
    linarith [hle e p hp]
  intro z hz
  rw [mem_ball,dist_eq_norm] at hz
  have hb := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hz)).2
  rw [Complex.sub_re,Complex.ofReal_re] at hb
  rw [(Complex.hasDerivAt_exp z).deriv,Complex.norm_exp,Real.exp_le_exp]
  linarith [hle e p hp]

theorem exp_nonpos (hw : Weight D t) (hf : Tube D t f)
    (hle : ∀ e, ∀ p ∈ D e, f e p ≤ 0) : Tube D t (fun e p => Real.exp (f e p)) :=
  exp_le hw hf hle

private def pulseC (j : ℕ) (z : ℂ) := Complex.exp (1 + j*z - Complex.exp z)

private def size (j : ℕ) := Real.exp (1 + (j:ℝ)^2)

private theorem pulse_bound (j : ℕ) (z : ℂ) (hz : |z.im| ≤ 1) :
    ‖pulseC j z‖ ≤ size j := by
  have hc : 1/2 ≤ Real.cos z.im := by
    have h := abs_le.mp hz
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := z.im),h.1,h.2]
  have hh := mul_le_mul_of_nonneg_left hc (Real.exp_pos z.re).le
  simp only [pulseC,size,Complex.norm_exp,Real.exp_le_exp,Complex.sub_re,Complex.add_re,
    Complex.one_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
    sub_zero,Complex.exp_re]
  rcases le_total z.re 0 with h|h
  · nlinarith [Real.exp_pos z.re,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) h]
  have hp := Real.pow_div_factorial_le_exp z.re h 2
  norm_num at hp
  nlinarith [sq_nonneg ((j:ℝ) - z.re / 2)]

private theorem pulse_derivative (j : ℕ) (z : ℂ) :
    HasDerivAt (pulseC j) (j*pulseC j z - pulseC (j+1) z) z := by
  have h := (((hasDerivAt_id' z).const_mul (j:ℂ)).const_add 1).sub (Complex.hasDerivAt_exp z)
  convert! h.cexp using 1
  unfold pulseC
  simp only [Pi.sub_apply]
  rw [Nat.cast_add,Nat.cast_one,show 1+((j:ℂ)+1)*z-Complex.exp z =
    (1+j*z-Complex.exp z)+z by ring, Complex.exp_add]
  ring

theorem pulse (hw : Weight D t) (hf : Tube D t f) (j : ℕ) :
    Tube D t (fun e p => Cross.pulse j (f e p)) := by
  have hs (i : ℕ) : 0 ≤ size i := (Real.exp_pos _).le
  refine mapped hw hf _ (pulseC j) (fun _ => by simp [pulseC,Cross.pulse])
    (fun _ => by unfold pulseC; fun_prop)
    (size j + (j*size j + size (j+1))) ?_
  intro e p _
  constructor
  · exact (pulse_bound j _ (by simp)).trans
      (le_add_of_nonneg_right (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hs _)) (hs _)))
  intro z hz
  rw [mem_ball,dist_eq_norm] at hz
  have hi : |z.im| ≤ 1 := by
    simpa using (Complex.abs_im_le_norm _).trans hz.le
  rw [(pulse_derivative j z).deriv]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_natCast]
  exact (add_le_add (mul_le_mul_of_nonneg_left (pulse_bound _ _ hi) (Nat.cast_nonneg _))
    (pulse_bound _ _ hi)).trans (le_add_of_nonneg_left (hs _))

theorem regular (hw : Weight D t) (hf : Tube D t f) {H : Cross.Height}
    (hh : Cross.Regular H) : Tube D t (fun e p => H e (f e p)) := by
  induction hh with
  | const z => exact const hw _
  | param => exact param hw
  | var => exact hf
  | add _ _ h g => exact h.add hw g
  | mul _ _ h g => exact h.mul hw g
  | sin _ h => exact h.sin hw
  | cos _ h => simpa only [Real.sin_add_pi_div_two] using (h.add hw (const hw (Real.pi/2))).sin hw
  | pulse j _ h => exact h.pulse hw j

end Plane.Approx.Tube
