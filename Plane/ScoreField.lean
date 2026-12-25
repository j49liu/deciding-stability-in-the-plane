import Plane.Score

/-!
# The field associated to a horizontal-band score

We first define the coefficients as products with the auxiliary
rational field. The two cancellation identities prove that both
coordinates have the required integer and sine syntax.
-/
noncomputable section
namespace Plane.Escape
open Real

abbrev Pt := Fin 2 → ℝ
abbrev Formula := ℕ → ℝ → ℝ → ℝ

def A (h x y : ℝ) : ℝ :=
  (2*h-1)/(1+h) - 2/(1+y^2) - (16+x^2)*sin y^2

def D (x y : ℝ) : ℝ := sin y^2 + 1/(1+x^2)

def brake (s : ℝ) : ℝ := (1-s^2*sin s^4)^2 + 2*s^2*sin s^8

theorem brake_pos (s : ℝ) : 0 < brake s := by
  by_cases h : s = 0
  · simp [brake,h]
  by_cases h' : sin s = 0
  · simp [brake,h']
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)

def factor (M : ℕ) (h x y : ℝ) := brake (x^2+y^2)^M * ((1+h)*(1+x^2))

theorem factor_pos (M : ℕ) {h : ℝ} (hh : 0 ≤ h) (x y : ℝ) : 0 < factor M h x y :=
  mul_pos (pow_pos (brake_pos _) _) (by positivity)

def rate (M : ℕ) (h x y : ℝ) : Pt :=
  ![factor M h x y * ((1+y^2)*(-1+x^2*A h x y)), factor M h x y * (-D x y)]

def field (M : ℕ) (H : Formula) (e : ℕ) (z : Pt) (i : Fin 2) : ℝ :=
  rate M (H e (z 0) (z 1)) (z 0) (z 1) i * z i

theorem rate_x (M : ℕ) {h : ℝ} (hh : 0 ≤ h) (x y : ℝ) :
    rate M h x y 0 = brake (x^2+y^2)^M * ((1+x^2) *
      (-(1+h)*(1+y^2) + x^2*((2*h-1)*(1+y^2) - 2*(1+h) -
        (1+h)*(1+y^2)*(16+x^2)*sin y^2))) := by
  simp only [rate, Matrix.cons_val_zero, factor, A]
  have hp : 0 < 1 + h := by positivity
  field_simp

theorem rate_y (M : ℕ) (h x y : ℝ) :
    rate M h x y 1 = brake (x^2+y^2)^M * (-(1+h) * ((1+x^2)*sin y^2 + 1)) := by
  simp only [rate, Matrix.cons_val_one, Matrix.cons_val_zero, factor, D]
  field_simp

variable {H : Formula} {U : ℕ → ℕ → Prop} (h : BandScore U H) (M : ℕ)

theorem brake_sine : Sine (fun _ (z : Pt) => brake ((z 0)^2+(z 1)^2)) := by
  have hs : Sine (fun _ (z : Pt) => (z 0)^2+(z 1)^2) :=
    ((Sine.coord 0).pow 2).add ((Sine.coord 1).pow 2)
  have hi := hs.sin (by simp)
  unfold brake
  simpa using (((Sine.const 1).sub ((hs.pow 2).mul (hi.pow 4))).pow 2).add
    (((Sine.const 2).mul (hs.pow 2)).mul (hi.pow 8))

include h

theorem rate_sine (i : Fin 2) :
    Sine (fun e (z : Pt) => rate M (H e (z 0) (z 1)) (z 0) (z 1) i) := by
  have h1 : Sine (fun _ (_ : Pt) => 1) := by simpa using (Sine.const (ι := Fin 2) 1)
  have h2 : Sine (fun _ (_ : Pt) => 2) := by simpa using (Sine.const (ι := Fin 2) 2)
  have h16 : Sine (fun _ (_ : Pt) => 16) := by simpa using (Sine.const (ι := Fin 2) 16)
  have hx := (Sine.coord (0 : Fin 2)).pow 2
  have hy := (Sine.coord (1 : Fin 2)).pow 2
  have hi := ((Sine.coord (1 : Fin 2)).sin (by simp)).pow 2
  have hh := h1.add h.syntax_
  have hp := h1.add hy
  fin_cases i
  · simp only [Fin.zero_eta,rate_x M (h.nonneg _ _ _)]
    exact (brake_sine.pow M).mul ((h1.add hx).mul ((hh.neg.mul hp).add
      (hx.mul (((((h2.mul h.syntax_).sub h1).mul hp).sub (h2.mul hh)).sub
        (((hh.mul hp).mul (h16.add hx)).mul hi)))))
  · simp only [Fin.mk_one,rate_y]
    exact (brake_sine.pow M).mul (hh.neg.mul ((((h1.add hx).mul hi).add h1)))

theorem field_sine (i : Fin 2) : Sine (fun e z => field M H e z i) :=
  (rate_sine h M i).mul (Sine.coord i)

theorem entire (e : ℕ) :
    ∃ F : (Fin 2 → ℂ) → Fin 2 → ℂ, Differentiable ℂ F ∧
      ∀ z : Pt, F (fun i => (z i : ℂ)) = fun i => (field M H e z i : ℂ) := by
  choose f hf he using fun i => (field_sine h M i).entire e
  exact ⟨fun z i => f i z, differentiable_pi.mpr hf, fun z => funext fun i => he i z⟩

theorem jacobian (e : ℕ) :
    HasFDerivAt (field M H e) ((-10 : ℝ) • ContinuousLinearMap.id ℝ Pt) 0 := by
  apply hasFDerivAt_pi''
  intro i
  have hd := ((rate_sine h M i).analytic e 0 (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have hr : rate M (H e 0 0) 0 0 i = -10 := by
    fin_cases i <;> norm_num [rate,factor,D,brake,h.origin]
  have ht := hd.mul (hasFDerivAt_apply (𝕜 := ℝ) i (0 : Pt))
  convert! ht using 1
  ext z
  simp [hr]

omit h in
theorem field_origin (e : ℕ) : field M H e 0 = 0 := by
  funext i
  simp [field]

end Plane.Escape
