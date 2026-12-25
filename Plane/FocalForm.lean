import Mathlib

/-!
# Homogeneous binary forms with parameters

Coefficients range over any rational algebra of real-valued functions.
It may be the algebra of polynomial functions of a finite parameter list,
or the constant functions with coefficients in a fixed number field.
-/

noncomputable section
namespace Plane.Focal
open Complex Finset

abbrev Scalar (α : Type) := α → ℂ → ℝ
abbrev Vector (α : Type) := α → ℂ → ℂ

variable {α : Type} {A : Subalgebra ℚ (α → ℝ)}

def mon (i j : ℕ) (_ : α) (z : ℂ) := z.re^i * z.im^j
def rad (_ : α) (z : ℂ) := z.re^2 + z.im^2
def radial (n : ℕ) (_ : α) (z : ℂ) := ‖z‖^(2*(n/2))
def J (_ : α) (z : ℂ) := I * z
def scale (c : α → ℝ) (H : Scalar α) (a : α) (z : ℂ) := c a * H a z
def Lie (H : Scalar α) (F : Vector α) (a : α) (z : ℂ) :=
  fderiv ℝ (H a) z (F a z)

inductive Form (A : Subalgebra ℚ (α → ℝ)) : ℕ → Scalar α → Prop
  | zero (n : ℕ) : Form A n 0
  | term {c : α → ℝ} (hc : c ∈ A) (i j : ℕ) : Form A (i+j) (scale c (mon i j))
  | add {n : ℕ} {H G : Scalar α} (h : Form A n H) (k : Form A n G) : Form A n (H + G)

def Field (A : Subalgebra ℚ (α → ℝ)) (n : ℕ) (F : Vector α) :=
  Form A n (fun a z => (F a z).re) ∧ Form A n (fun a z => (F a z).im)

theorem rational (A : Subalgebra ℚ (α → ℝ)) (q : ℚ) : (fun _ : α => (q:ℝ)) ∈ A :=
  A.algebraMap_mem q

theorem natural (A : Subalgebra ℚ (α → ℝ)) (n : ℕ) : (fun _ : α => (n:ℝ)) ∈ A := by
  simpa using rational A n

theorem inverse (A : Subalgebra ℚ (α → ℝ)) (n : ℕ) :
    (fun _ : α => (n:ℝ)⁻¹) ∈ A := by
  simpa using rational A (n:ℚ)⁻¹

theorem rad_eq (a : α) (z : ℂ) : rad a z = ‖z‖^2 := by
  rw [Complex.sq_norm]
  simp [rad,normSq_apply,sq]

namespace Form
variable {n m : ℕ} {H G : Scalar α}

theorem mono (A : Subalgebra ℚ (α → ℝ)) (i j : ℕ) : Form A (i+j) (mon i j) := by
  have h : scale (1 : α → ℝ) (mon i j) = mon i j := by funext a z; simp [scale]
  rw [← h]
  exact term A.one_mem i j

theorem radius (A : Subalgebra ℚ (α → ℝ)) : Form A 2 rad := by
  have h : (rad : Scalar α) = mon 2 0 + mon 0 2 := by funext a z; simp [rad,mon]
  rw [h]
  exact (mono A 2 0).add (mono A 0 2)

theorem smul (h : Form A n H) {c : α → ℝ} (hc : c ∈ A) : Form A n (scale c H) := by
  induction h with
  | zero n => simpa [show scale c (0 : Scalar α) = 0 from by funext a z; simp [scale]] using zero (A := A) n
  | @term d hd i j =>
    rw [show scale c (scale d (mon i j)) = scale (c*d) (mon i j) from by
      funext a z; simp [scale,mul_assoc]]
    exact term (A.mul_mem hc hd) _ _
  | @add n H G _ _ ih ig =>
    rw [show scale c (H+G) = scale c H + scale c G from by funext a z; simp [scale,mul_add]]
    exact ih.add ig

theorem neg (h : Form A n H) : Form A n (-H) := by
  rw [show -H = scale (-1) H from by funext a z; simp [scale]]
  exact h.smul (A.neg_mem A.one_mem)

theorem sub (h : Form A n H) (k : Form A n G) : Form A n (H-G) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem mul (h : Form A n H) (k : Form A m G) : Form A (n+m) (H*G) := by
  induction h with
  | zero n => rw [zero_mul]; exact zero _
  | @term c hc i j =>
    induction k with
    | zero m => rw [mul_zero]; exact zero _
    | @term d hd u v =>
      rw [show scale c (mon i j) * scale d (mon u v) = scale (c*d) (mon (i+u) (j+v))
        from by funext a z; simp [scale,mon,pow_add]; ring,
        show i+j+(u+v) = i+u+(j+v) by omega]
      exact term (A.mul_mem hc hd) _ _
    | add _ _ ih ig => rw [mul_add]; exact ih.add ig
  | add _ _ ih ig => rw [add_mul]; exact ih.add ig

theorem sum {ι : Type*} (s : Finset ι) {G : ι → Scalar α}
    (h : ∀ i ∈ s, Form A n (G i)) : Form A n (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [sum_empty]; exact zero _
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem analytic (h : Form A n H) (a : α) (z : ℂ) : AnalyticAt ℝ (H a) z := by
  induction h with
  | zero => exact analyticAt_const
  | @term c hc i j =>
    exact (analyticAt_const (v := c a)).mul (((reCLM.analyticAt z).pow i).mul ((imCLM.analyticAt z).pow j))
  | add _ _ ih ig => exact ih.add ig

theorem homogeneous (h : Form A n H) (a : α) (r : ℝ) (z : ℂ) :
    H a (r • z) = r^n * H a z := by
  induction h with
  | zero => simp
  | term => simp [scale,mon,mul_pow,pow_add]; ring
  | add _ _ ih ig => simp only [Pi.add_apply,ih,ig,mul_add]

theorem diff (h : Form A n H) (a : α) (z : ℂ) :
    DifferentiableAt ℝ (H a) z := (h.analytic _ _).differentiableAt

end Form
end Plane.Focal
