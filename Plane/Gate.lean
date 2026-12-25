import Plane.PatchBound
import Plane.CutoffDefs

/-! # The active set for the angular cutoff -/
noncomputable section
namespace Plane.Gate
open Tame Pole Patch

abbrev Formula := ℝ → ℝ → ℝ
def T (z : ℂ) := 1/‖z‖^2
def slope (z : ℂ) := z.re / z.im
def angle (w : Space) := w 0 * (w 1)⁻¹
def gap (H : Formula) (z : ℂ) := 1 - H (slope z) (T z)
def active (H : Formula) := {z : ℂ | z.im ≠ 0 ∧ 0 < gap H z}
def size (H : Formula) (r : ℝ) (z : ℂ) :=
  r * (2 + T z + slope z ^ 2 + (gap H z)⁻¹)

theorem real_T (x : ℂ) : reciprocal (embed x) = (T x : ℂ) := by
  simp [reciprocal,sq_real,T]

theorem real_angle (x : ℂ) : angle (embed x) = (slope x : ℂ) := by
  change (x.re : ℂ) * (x.im : ℂ)⁻¹ = ((x.re / x.im:ℝ):ℂ)
  rw [Complex.ofReal_div,div_eq_mul_inv]

def Represents (h : ℂ → ℝ) (g : Space → ℂ) : Prop :=
  (∀ z, g (embed z) = (h z : ℂ)) ∧
  ∀ (D : Set ℂ) (U : ℂ → ℝ), (∀ x ∈ D, 2 ≤ U x) →
    Good D U embed angle → Good D U embed reciprocal → Good D U embed g

theorem sine {p : ℕ → Escape.Pt → ℝ} (h : Sine p) (e : ℕ) :
    ∃ g, Represents (fun z => p e ![slope z,T z]) g := by
  induction h with
  | const n => exact ⟨_,fun _ => rfl,fun _ _ hu _ _ => good_const hu ((n : ℝ) : ℂ)⟩
  | param => exact ⟨_,fun _ => rfl,fun _ _ hu _ _ => good_const hu ((e : ℝ) : ℂ)⟩
  | coord i =>
    fin_cases i
    · exact ⟨_,real_angle,fun _ _ _ h _ => h⟩
    · exact ⟨_,real_T,fun _ _ _ _ h => h⟩
  | add _ _ hf hg =>
    obtain ⟨f,he,hf⟩ := hf
    obtain ⟨g,he',hg⟩ := hg
    refine ⟨fun w => f w + g w,fun z => by simp [he,he'],?_⟩
    exact fun _ _ hu hq ht => Good.add hu (hf _ _ hu hq ht) (hg _ _ hu hq ht)
  | mul _ _ hf hg =>
    obtain ⟨f,he,hf⟩ := hf
    obtain ⟨g,he',hg⟩ := hg
    refine ⟨fun w => f w * g w,fun z => by simp [he,he'],?_⟩
    exact fun _ _ hu hq ht => Good.mul hu (hf _ _ hu hq ht) (hg _ _ hu hq ht)
  | sin _ _ hf =>
    obtain ⟨f,he,hf⟩ := hf
    refine ⟨fun w => Complex.sin (f w),fun z => by simp [he],?_⟩
    exact fun _ _ hu hq ht => Good.sin hu (hf _ _ hu hq ht) (fun _ _ => by simp [he])

variable {H : Formula} {r : ℝ} {x : ℂ}

theorem limits (hr : 2 ≤ r) (hx : x ∈ active H) :
    2 ≤ size H r x ∧ r ≤ size H r x ∧ T x ≤ size H r x ∧
    (gap H x)⁻¹ ≤ size H r x ∧ |x.im|⁻¹ ≤ size H r x := by
  have ht : 0 ≤ T x := by unfold T; positivity
  have ha := inv_pos.mpr hx.2
  have he : (|x.im|⁻¹)^2 = T x * (1 + slope x ^ 2) := by
    have hn := hx.1
    have hs : x ≠ 0 := fun h => hn (h ▸ rfl)
    have hp := norm_ne_zero_iff.mpr hs
    rw [inv_pow,sq_abs,T,slope]
    field_simp
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  have hl : |x.im|⁻¹ ≤ 1+T x+slope x ^ 2 := by
    nlinarith [sq_nonneg (T x-(1+slope x ^ 2)),sq_nonneg (slope x)]
  have hm := mul_le_mul_of_nonneg_right hr
    (by positivity : 0 ≤ 2+T x+slope x ^ 2+(gap H x)⁻¹)
  unfold size
  refine ⟨by linarith [sq_nonneg (slope x)],?_,by linarith [sq_nonneg (slope x)],
    by linarith [sq_nonneg (slope x)],by linarith [sq_nonneg (slope x)]⟩
  exact le_mul_of_one_le_right (by linarith) (by linarith [sq_nonneg (slope x)])

theorem gap_large (hs : ∀ u v, 0 ≤ H u v) (hx : x ∈ active H) :
    1 ≤ (gap H x)⁻¹ :=
  (one_le_inv₀ hx.2).mpr (sub_le_self _ (hs _ _))

end Plane.Gate
