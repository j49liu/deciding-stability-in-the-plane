import Plane.ScoreField

/-! # Pointwise sign conditions and the only equilibrium -/
noncomputable section
namespace Plane.Escape
open Real

variable {h x y : ℝ}

theorem D_pos (x y : ℝ) : 0 < D x y := by unfold D; positivity

theorem D_le (x y : ℝ) : D x y ≤ 2 := by
  have : 1 / (1+x^2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  unfold D
  linarith [sin_sq_le_one y]

theorem score_ratio (hh : 0 ≤ h) : (2*h-1)/(1+h) < 2 :=
  (div_lt_iff₀ (by positivity)).mpr (by linarith)

theorem A_le (hh : 0 ≤ h) (x y : ℝ) : A h x y ≤ 2 - (16+x^2)*sin y^2 := by
  unfold A
  linarith [score_ratio hh, show 0 < 2/(1+y^2) by positivity]

theorem A_upper (hh : 0 ≤ h) (x y : ℝ) : A h x y ≤ 2 :=
  (A_le hh x y).trans (sub_le_self _ (by positivity))

theorem A_neg_of_low (hh : 0 ≤ h) (hl : h < 1/4) (x y : ℝ) : A h x y < 0 := by
  have : (2*h-1)/(1+h) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  unfold A
  linarith [show 0 < 2/(1+y^2) by positivity, show 0 ≤ (16+x^2)*sin y^2 by positivity]

theorem A_neg_of_low_height (hh : 0 ≤ h) (hy : |y| ≤ 1) (x : ℝ) : A h x y < 0 := by
  have hsin : |y| / 2 ≤ |sin y| := by
    have h₁ : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
    exact (show |y| / 2 = 1/2 * |y| by ring).le.trans
      ((mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans
        (mul_abs_le_abs_sin (by linarith [pi_gt_three])))
  have hs := pow_le_pow_left₀ (by positivity) hsin 2
  rw [sq_abs,div_pow,sq_abs] at hs
  have hr : 2 - 2*y^2 ≤ 2/(1+y^2) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (y^2)])
  unfold A
  nlinarith [score_ratio hh,sq_nonneg (x*sin y)]

theorem inward_strip (hh : 0 ≤ h) (hx : |x| ≤ 1/2) (y : ℝ) :
    -1 + x^2 * A h x y ≤ -1/2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hs
  linarith [mul_le_mul_of_nonneg_left (A_upper hh x y) (sq_nonneg x)]

theorem rate_y_neg (M : ℕ) (hh : 0 ≤ h) (x y : ℝ) : rate M h x y 1 < 0 :=
  mul_neg_of_pos_of_neg (factor_pos M hh x y) (neg_neg_of_pos (D_pos x y))

theorem rate_x_neg (M : ℕ) (hh : 0 ≤ h) (hA : -1+x^2*A h x y < 0) :
    rate M h x y 0 < 0 :=
  mul_neg_of_pos_of_neg (factor_pos M hh x y) (mul_neg_of_pos_of_neg (by positivity) hA)

theorem rate_x_neg_of_A (M : ℕ) (hh : 0 ≤ h) (hA : A h x y ≤ 0) :
    rate M h x y 0 < 0 :=
  rate_x_neg M hh (by linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hA])

variable {H : Formula} {U : ℕ → ℕ → Prop} (hs : BandScore U H) (M : ℕ)

include hs in
theorem equilibrium_iff (e : ℕ) (z : Pt) : field M H e z = 0 ↔ z = 0 := by
  refine ⟨fun hz => ?_, fun hz => by rw [hz,field_origin]⟩
  have hn := hs.nonneg e (z 0) (z 1)
  have hy : z 1 = 0 :=
    (mul_eq_zero.mp (congrFun hz 1)).resolve_left (rate_y_neg M hn _ _).ne
  have ha := A_neg_of_low_height hn (show |z 1| ≤ 1 by simp [hy]) (z 0)
  have hx : z 0 = 0 :=
    (mul_eq_zero.mp (congrFun hz 0)).resolve_left (rate_x_neg_of_A M hn ha.le).ne
  funext i
  fin_cases i
  · exact hx
  · exact hy

include hs in
theorem accepted_barrier (e n : ℕ) (hn : U e n) :
    ∃ η : ℝ, 0 < η ∧ ∀ T : ℝ, ∃ R : ℝ, T < R ∧ 0 < R ∧
      ∀ x y, |x| = R → |abs y - π * n| < η → rate M (H e x y) x y 0 < 0 := by
  obtain ⟨η,hη,h⟩ := hs.accepted e n hn
  refine ⟨η,hη,fun T => ?_⟩
  obtain ⟨R,hR,hR',ha⟩ := h T
  refine ⟨R,hR,hR',fun x y hx hy => ?_⟩
  have hl : H e x y < 1/4 := by
    rcases eq_or_eq_neg_of_abs_eq hx with hx|hx
    · rw [hx]; exact (ha y hy).1
    · rw [hx]; exact (ha y hy).2
  exact rate_x_neg_of_A M (hs.nonneg _ _ _) (A_neg_of_low (hs.nonneg _ _ _) hl _ _).le


open Filter Topology

private theorem periodic_constant {f c : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic f T) (hc : ∀ t, c t < 0)
    (hd : ∀ t, HasDerivAt f (c t * f t) t) (t : ℝ) : f t = 0 := by
  have hsq (s : ℝ) : HasDerivAt (fun u => f u ^ 2) (2 * c s * f s ^ 2) s := by
    convert (hd s).pow 2 using 1
    norm_num
    ring
  have ha : Antitone (fun u => f u ^ 2) := antitone_of_hasDerivAt_nonpos hsq
    (fun s => mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hc s).le) (sq_nonneg _))
  have he : (fun u => f u ^ 2) =ᶠ[𝓝 t] (fun _ => f t ^ 2) := by
    filter_upwards [Ioo_mem_nhds (show t - T < t by linarith)
      (show t < t + T by linarith)] with u hu
    have h₁ := ha hu.1.le
    have h₂ := ha hu.2.le
    dsimp only at h₁ h₂
    rw [show f (t-T) = f t by simpa using (hp (t-T)).symm] at h₁
    rw [hp t] at h₂
    exact le_antisymm h₁ h₂
  have hz := (hsq t).unique ((hasDerivAt_const t (f t ^ 2)).congr_of_eventuallyEq he)
  by_contra hn
  exact mul_ne_zero (mul_ne_zero two_ne_zero (hc t).ne) (pow_ne_zero _ hn) hz

include hs in
/-- Every periodic solution is identically zero. -/
theorem periodic_only_zero {e : ℕ} {z : ℝ → Pt} {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic z T)
    (hd : ∀ t i, HasDerivAt (fun s => z s i) (field M H e (z t) i) t) :
    ∀ t, z t = 0 := by
  have h₀ (t : ℝ) := hs.nonneg e (z t 0) (z t 1)
  have hy : ∀ t, z t 1 = 0 := periodic_constant (f := fun t => z t 1) hT
    (fun t => congrFun (hp t) 1) (fun t => rate_y_neg M (h₀ t) _ _) (fun t => hd t 1)
  have hx : ∀ t, z t 0 = 0 := periodic_constant (f := fun t => z t 0) hT
    (fun t => congrFun (hp t) 0)
    (fun t => rate_x_neg_of_A M (h₀ t)
      (A_neg_of_low_height (h₀ t) (show |z t 1| ≤ 1 by simp [hy t]) (z t 0)).le)
    (fun t => hd t 0)
  intro t
  funext i
  fin_cases i
  · exact hx t
  · exact hy t

end Plane.Escape
