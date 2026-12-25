import Plane.FlowDerivative

/-!
# The two analytic charts for a finite sum of homogeneous fields

The transition formula uses the derivative of inversion without the
time reversal of the escape construction. It is analytic at infinity,
including when several top homogeneous components vanish.
-/

open Set Filter Topology

namespace Plane.Evolution.PolynomialChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : ℕ → E → E} {d : ℕ}

def Homogeneous (F : ℕ → E → E) (d : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 d, ∀ r : ℝ, ∀ w, F j (r • w) = (r^j) • F j w

noncomputable def speed (d : ℕ) (w : E) : ℝ := ((1+‖w‖^2)^d)⁻¹

noncomputable def plane (d : ℕ) (F : ℕ → E → E) (z : E) :=
  speed d z • ∑ j ∈ Finset.Icc 1 d, F j z

noncomputable def reverseSum (d : ℕ) (F : ℕ → E → E) (w : E) :=
  ∑ j ∈ Finset.Icc 1 d, ((‖w‖^2)^(d-j)) • F j w

noncomputable def infinity (d : ℕ) (F : ℕ → E → E) (w : E) :=
  speed d w • (‖w‖^2 • reverseSum d F w -
    (2 * inner ℝ w (reverseSum d F w)) • w)

omit [InnerProductSpace ℝ E] in
theorem speed_pos (d : ℕ) (w : E) : 0 < speed d w := by unfold speed; positivity

@[simp] theorem infinity_zero (d : ℕ) (F : ℕ → E → E) :
    infinity d F 0 = 0 := by simp [infinity]

private theorem cancel_powers {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : j ≤ d) :
    ((1+s⁻¹)^d)⁻¹ * (s⁻¹)^j = ((1+s)^d)⁻¹ * s^(d-j) := by
  have he : 1+s⁻¹ = (1+s)/s := by field_simp; ring
  rw [he,div_pow,inv_pow,inv_div]
  have hpow : s ^ (d-j) = s^d / s^j := by
    rw [eq_div_iff (pow_ne_zero _ hs.ne'), ← pow_add, Nat.sub_add_cancel hj]
  rw [hpow]
  field_simp

theorem plane_inverted (h : Homogeneous F d) {w : E} (hw : w ≠ 0) :
    plane d F (invPoint w) = speed d w • reverseSum d F w := by
  unfold plane reverseSum
  rw [Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold speed
  rw [invPoint_norm,inv_pow,invPoint_def,h _ hj,smul_smul,smul_smul]
  rw [cancel_powers (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)) (Finset.mem_Icc.mp hj).2]

theorem transition (h : Homogeneous F d) (w : E) :
    infinity d F w = - invField (plane d F) w := by
  by_cases hw : w = 0
  · simp [hw]
  rw [infinity,invField,plane_inverted h hw,real_inner_smul_right]
  module

theorem transition_derivative (h : Homogeneous F d) {γ : ℝ → E} {t : ℝ}
    (hγ : HasDerivAt γ (plane d F (γ t)) t) (hn : γ t ≠ 0) :
    HasDerivAt (fun s => invPoint (γ s)) (infinity d F (invPoint (γ t))) t := by
  have ht := invPoint_hasDerivAt (X := fun z => - plane d F z)
    (γ := γ) (t := t) (by simpa using hγ) hn
  rw [transition h]
  convert ht using 1
  simp only [invField,inner_neg_right]
  module

private theorem analytic_inner {f g : E → E} {x : E} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun y => inner ℝ (f y) (g y)) x := by
  let A : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  exact (A.analyticAt_bilinear _).comp₂ hf hg

private theorem analytic_norm_sq (x : E) :
    AnalyticAt ℝ (fun y : E => ‖y‖^2) x := by
  simpa only [id_eq,real_inner_self_eq_norm_sq] using
    analytic_inner (x := x) analyticAt_id analyticAt_id

theorem analytic_speed (d : ℕ) (x : E) : AnalyticAt ℝ (speed d) x := by
  have h : AnalyticAt ℝ (fun y : E => (1+‖y‖^2)^d) x :=
    (analyticAt_const.add (analytic_norm_sq x)).pow d
  exact h.inv (by positivity)

theorem analytic_charts (h : ∀ j ∈ Finset.Icc 1 d, ∀ x, AnalyticAt ℝ (F j) x)
    (x : E) : AnalyticAt ℝ (plane d F) x ∧ AnalyticAt ℝ (infinity d F) x := by
  have hsum : AnalyticAt ℝ (reverseSum d F) x := by
    exact Finset.analyticAt_fun_sum (f := fun j y => (‖y‖^2)^(d-j) • F j y)
      _ (fun j hj => ((analytic_norm_sq x).pow _).smul (h _ hj _))
  constructor
  · exact (analytic_speed d x).smul
      (Finset.analyticAt_fun_sum (f := F) _ (fun j hj => h _ hj _))
  · have hinner := analytic_inner analyticAt_id hsum
    have hmul : AnalyticAt ℝ (fun y => 2 * inner ℝ y (reverseSum d F y)) x :=
      analyticAt_const.mul hinner
    exact (analytic_speed d x).smul
      (((analytic_norm_sq x).smul hsum).sub (hmul.smul analyticAt_id))


/-- A binary form of degree j. Each complex coefficient supplies the
two real components of the corresponding monomial. -/
noncomputable def forms (C : ℕ → ℕ → ℂ) (j : ℕ) (w : ℂ) :=
  ∑ i ∈ Finset.range (j+1), (w.re^i * w.im^(j-i)) • C j i

theorem forms_homogeneous (C : ℕ → ℕ → ℂ) (d : ℕ) : Homogeneous (forms C) d := by
  intro j _ r w
  unfold forms
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,mul_pow,mul_pow,
    smul_smul,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hij]

theorem forms_analytic (C : ℕ → ℕ → ℂ) (j : ℕ) (w : ℂ) :
    AnalyticAt ℝ (forms C j) w := by
  unfold forms
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (((Complex.reCLM.analyticAt w).pow i).mul
    ((Complex.imCLM.analyticAt w).pow (j-i))).smul analyticAt_const

theorem binary_charts (C : ℕ → ℕ → ℂ) (d : ℕ) (w : ℂ) :
    AnalyticAt ℝ (plane d (forms C)) w ∧ AnalyticAt ℝ (infinity d (forms C)) w ∧
    infinity d (forms C) w = -invField (plane d (forms C)) w := by
  have h := analytic_charts (d := d) (F := forms C) (fun j _ => forms_analytic C j) w
  exact ⟨h.1,h.2,transition (forms_homogeneous C d) w⟩


theorem plane_eq_zero_iff (d : ℕ) (F : ℕ → E → E) (w : E) :
    plane d F w = 0 ↔ ∑ j ∈ Finset.Icc 1 d, F j w = 0 := by
  rw [plane,smul_eq_zero]
  exact or_iff_right (speed_pos d w).ne'

theorem invField_eq_zero_iff {w : E} (hw : w ≠ 0) (X : E → E) :
    invField X w = 0 ↔ X (invPoint w) = 0 := by
  have hn := norm_ne_zero_iff.mpr hw
  constructor
  · intro h
    have hi := invField_radial X w
    rw [h,inner_zero_right,eq_comm,mul_eq_zero] at hi
    have hh := hi.resolve_left (pow_ne_zero 4 hn)
    conv_lhs at hh => lhs; rw [invPoint_def]
    rw [real_inner_smul_left,mul_eq_zero] at hh
    have hz := hh.resolve_left (inv_ne_zero (pow_ne_zero 2 hn))
    rw [invField,hz,mul_zero,zero_smul,zero_sub,neg_eq_zero,smul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero 2 hn)
  · intro h
    simp [invField,h]

theorem infinity_eq_zero_iff (h : Homogeneous F d) {w : E} (hw : w ≠ 0) :
    infinity d F w = 0 ↔ ∑ j ∈ Finset.Icc 1 d, F j (invPoint w) = 0 := by
  rw [transition h,neg_eq_zero,invField_eq_zero_iff hw,plane_eq_zero_iff]

end Plane.Evolution.PolynomialChart
