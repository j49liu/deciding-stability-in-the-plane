import Plane.FocalForm

/-! # Lie derivatives of forms -/
noncomputable section
namespace Plane.Focal
open Complex Finset

variable {α : Type} {A : Subalgebra ℚ (α → ℝ)} {n m : ℕ}
    {H G : Scalar α} {F : Vector α}

theorem mon_lie (i j : ℕ) (F : Vector α) (a : α) (z : ℂ) :
    Lie (mon i j) F a z =
      i * z.re^(i-1)*z.im^j*(F a z).re + j*z.re^i*z.im^(j-1)*(F a z).im := by
  have hd := ((reCLM.hasFDerivAt (x := z)).pow i).mul ((imCLM.hasFDerivAt (x := z)).pow j)
  rw [Lie,show fderiv ℝ (mon i j a) z = _ from hd.fderiv]
  simp [nsmul_eq_mul]
  ring

theorem lie_zero (F : Vector α) : Lie (0 : Scalar α) F = 0 := by
  funext a z
  simp [Lie]

theorem Form.lie_add (h : Form A n H) (k : Form A m G) (F : Vector α) :
    Lie (H + G) F = Lie H F + Lie G F := by
  funext a z
  simp only [Lie,Pi.add_apply, fderiv_add (h.diff a z) (k.diff a z),add_apply]

theorem Form.lie_mul (h : Form A n H) (k : Form A m G) (F : Vector α) :
    Lie (H * G) F = H * Lie G F + G * Lie H F := by
  funext a z
  simp only [Lie,Pi.mul_apply, Pi.add_apply, fderiv_mul (h.diff a z) (k.diff a z),
    add_apply,smul_apply,smul_eq_mul]

theorem Form.lie_smul (h : Form A n H) (c : α → ℝ) (F : Vector α) :
    Lie (scale c H) F = scale c (Lie H F) := by
  funext a z
  change fderiv ℝ (fun x => c a * H a x) z (F a z) = c a * fderiv ℝ (H a) z (F a z)
  rw [((h.diff a z).hasFDerivAt.const_mul (c a)).fderiv]
  rfl

theorem Form.lie_neg (h : Form A n H) (F : Vector α) : Lie (-H) F = -(Lie H F) := by
  funext a z
  rw [show -H = scale (-1) H by funext a z; simp [scale], h.lie_smul]
  simp [scale]

theorem rad_lie (α : Type) : Lie (rad : Scalar α) J = 0 := by
  rw [show (rad : Scalar α) = mon 2 0 + mon 0 2 by funext a z; simp [mon,rad],
      (Form.mono ⊤ 2 0).lie_add (Form.mono ⊤ 0 2)]
  funext a z
  simp [mon_lie,J]
  ring

theorem Form.lie (h : Form A n H) (k : Field A m F) :
    Form A (n-1+m) (Lie H F) := by
  induction h with
  | zero => rw [lie_zero]; exact zero _
  | @add n H G h g ih ig => rw [h.lie_add g]; exact ih.add ig
  | @term c hc i j =>
    rw [(mono A i j).lie_smul]
    apply Form.smul _ hc
    rw [show Lie (mon i j) F =
      scale (fun _ => (i:ℝ)) (mon (i-1) j * (fun a z => (F a z).re)) +
      scale (fun _ => (j:ℝ)) (mon i (j-1) * (fun a z => (F a z).im)) by
        funext a z; simp [mon,scale,mon_lie]; ring]
    apply Form.add
    · by_cases hi : i = 0
      · subst i
        simp only [show ∀ L : Scalar α, scale (fun _ => ((0:ℕ):ℝ)) L = 0 by
          intro L; funext a z; simp [scale],zero]
      · rw [show i+j-1 = i-1+j by omega]
        exact ((mono A _ _).mul k.1).smul (natural A i)
    · by_cases hj : j = 0
      · subst j
        simp only [show ∀ L : Scalar α, scale (fun _ => ((0:ℕ):ℝ)) L = 0 by
          intro L; funext a z; simp [scale],zero]
      · rw [show i+j-1 = i+(j-1) by omega]
        exact ((mono A _ _).mul k.2).smul (natural A j)

end Plane.Focal
