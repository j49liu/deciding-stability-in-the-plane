import Plane.Series
import Plane.Signs

/-! # Entire functions with prescribed positive zeros -/
noncomputable section
namespace Plane.Interpolation
open Plane.Radial Plane.ODE
open scoped ComplexConjugate ContDiff

variable {R : ℕ → ℕ → Prop} (w : Schedule R)

theorem series_real (x : ℝ) : ((A w x).re : ℂ) = A w x := by
  apply Complex.conj_eq_iff_re.mp
  have he (t : ℕ) : conj (term w t x) = term w t x := by
    have hc : conj (C (site t) x) = C (site t) x := Complex.conj_eq_iff_re.mpr (real _ _)
    by_cases h : w.test t <;> simp [term,h,hc]
  simp only [A,Complex.conj_tsum,he]

def I := B Odd
def fixed (z : ℂ) := I z + A w z

theorem split (z : ℂ) :
    (fixed w z + fixed w (-z))/2 = I z ∧ (fixed w z - fixed w (-z))/2 = A w z := by
  simp only [fixed,I,even,odd]
  constructor <;> ring

theorem fixed_entire : Differentiable ℂ (fixed w) := (entire Odd).add (series_entire w)

def profile (e : ℕ) (s : ℝ) :=
  Real.exp (1-Real.exp s) * ((I s).re^2 + (A w ((2:ℂ)^e * s)).re^2)

def extension (e : ℕ) (z : ℂ) :=
  Complex.exp (1-Complex.exp z) * (I z^2 + A w (2^e*z)^2)

theorem extends_real (e : ℕ) (s : ℝ) :
    (profile w e s : ℂ) = extension w e s := by
  have hr : ((A w (2^e*s)).re : ℂ) = A w (2^e*s) := by
    simpa using series_real w ((2:ℝ)^e*s)
  unfold profile extension I
  push_cast
  rw [real,hr]

theorem extends_entire (e : ℕ) : Differentiable ℂ (extension w e) := by
  have hi : Differentiable ℂ I := entire _
  have ha := series_entire w
  unfold extension
  fun_prop

theorem smooth (e : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (profile w e) := by
  have hc : ContDiff ℂ n (extension w e) :=
    (extends_entire w e).differentiableOn.analyticOnNhd isOpen_univ |>.contDiff
  have h := Complex.reCLM.contDiff.comp
    ((hc.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)
  simpa [Function.comp_def,← extends_real] using h

theorem positive (e : ℕ) (s : ℝ) : 0 ≤ profile w e s := by unfold profile; positivity

@[simp] theorem at_zero (e : ℕ) : profile w e 0 = 1 := by
  simp [profile,I,origin,zero_origin]

theorem base_zero {x : ℝ} (hx : 0 < x) :
    (I x).re = 0 ↔ ∃ n : ℕ, x = 2*(n:ℝ)+1 := by
  rw [← Complex.ofReal_eq_zero,I,real,zero_iff _ hx]
  constructor
  · rintro ⟨k,⟨n,hn⟩,rfl⟩
    exact ⟨n,by exact_mod_cast hn⟩
  · rintro ⟨n,rfl⟩
    exact ⟨2*n,⟨n,rfl⟩,by push_cast; rfl⟩

theorem zeros (e : ℕ) {x : ℝ} (hx : 0 < x) :
    profile w e x = 0 ↔ ∃ n : ℕ, x = 2*(n:ℝ)+1 ∧ ¬ R e n := by
  have he (n : ℕ) :
      (A w (2^e * (Complex.ofReal (2*n+1)))).re = 0 ↔ ¬ R e n := by
    have h := not_congr (at_node w e n)
    rw [not_not,← Complex.ofReal_natCast,← series_real w (node e n),Complex.ofReal_eq_zero] at h
    simpa [node] using h
  have sq_add_sq_eq_zero_iff (a b : ℝ) : a^2+b^2 = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro h; constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]
    · rintro ⟨rfl,rfl⟩; norm_num
  simp only [profile,mul_eq_zero,(Real.exp_pos _).ne',false_or,
    sq_add_sq_eq_zero_iff,base_zero hx]
  constructor
  · rintro ⟨⟨n,rfl⟩,h⟩
    exact ⟨n,rfl,(he n).mp h⟩
  · rintro ⟨n,rfl,h⟩
    exact ⟨⟨n,rfl⟩,(he n).mpr h⟩

theorem gas_iff (e : ℕ) : GAS (field (-profile w e)) ↔ ∀ n, R e n := by
  rw [global_attract (A := -profile w e) (smooth w e).neg]
  constructor
  · intro h n
    by_contra hn
    have hx : 0 < 2*(n:ℝ)+1 := by positivity
    exact (neg_neg_iff_pos.mp (h _ hx)).ne' ((zeros w e hx).mpr ⟨n,rfl,hn⟩)
  · intro h x hx
    apply neg_neg_of_pos
    refine lt_of_le_of_ne (positive w e x) ?_
    intro hh
    obtain ⟨n,_,hn⟩ := (zeros w e hx).mp hh.symm
    exact hn (h n)

end Plane.Interpolation
