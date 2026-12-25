import Plane.EulerDefs
import Plane.OscComplete

/-!
# One Euler step of a maximal flow

If a numerical point is in the radius-R ball and its current error
is at most one quarter, the next exact arc cannot reach radius R+1.
Bounded continuation therefore gives existence for the entire step.
-/

namespace Plane.Euler
open Evolution Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Evolution E} {F : E → E} {R M H : ℕ} {δ : ℝ} {x y w : E}

private theorem displacement (hf : Traces f F) (hb : Bounds F R M)
    {T : ℝ} (hl : f.live x T) (hs : ∀ t ∈ Icc (0:ℝ) T, ‖f.run x t‖ ≤ (R:ℝ)+1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : ‖f.run x t - x‖ ≤ M*t := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := f.run x) (f' := fun t => F (f.run x t))
    (fun u hu => (hf x u hu.1 (live_mono hl hu)).hasDerivWithinAt)
    (fun u hu => hb.speed _ (hs u (Ico_subset_Icc_self hu))) t ht
  simpa only [f.start,sub_zero] using h

variable [ProperSpace E]

theorem segment (hf : Traces f F) (hb : Bounds F R M) (hd : Small M H δ)
    (hx : ‖x‖ ≤ (R:ℝ)+1/4) :
    f.live x δ ∧ ∀ t ∈ Icc 0 δ, ‖f.run x t - x‖ ≤ M*t := by
  have hstay (t : ℝ) (ht : t ∈ Icc 0 δ) (hl : f.live x t) :
      ‖f.run x t‖ ≤ (R:ℝ)+1 := by
    by_contra! h
    obtain ⟨s,hs,he,hm⟩ := first_exit (show ‖x‖ < (R:ℝ)+1 by linarith) ht.1 hl h.le
    have hu := displacement hf hb (live_mono hl hs) hm (right_mem_Icc.mpr hs.1)
    linarith [norm_le_norm_sub_add (f.run x s) x,
      mul_le_mul_of_nonneg_left (hs.2.trans ht.2) (Nat.cast_nonneg (α := ℝ) M),hd.speed]
  have hl := live_of_finite_bound hd.pos.le hstay
  exact ⟨hl,fun _ ht => displacement hf hb hl (fun t ht => hstay t ht (live_mono hl ht)) ht⟩

theorem step (hf : Traces f F) (hb : Bounds F R M) (hd : Small M H δ)
    (hy : ‖y‖ ≤ R) (he : ‖x - y‖ ≤ 1/4) (hw : ‖w - (y + δ • F y)‖ ≤ δ^2) :
    f.live x δ ∧ ‖f.run x δ - w‖ ≤
      (1 + M*δ) * ‖x-y‖ + δ^2 * (1 + (M:ℝ)^2) := by
  have hx : ‖x‖ ≤ (R:ℝ)+1/4 := by linarith [norm_le_norm_sub_add x y]
  obtain ⟨hl,hm⟩ := segment hf hb hd hx
  let q (t : ℝ) := f.run x t - t • F y
  have hdq (t : ℝ) (ht : t ∈ Icc 0 δ) :
      HasDerivWithinAt q (F (f.run x t) - F y) (Icc 0 δ) t := by
    have ha : HasDerivAt (fun t : ℝ => t • F y) (F y) t := by
      simpa using (hasDerivAt_id' t).smul_const (F y)
    exact ((hf x t ht.1 (live_mono hl ht)).sub ha).hasDerivWithinAt
  have hbq (t : ℝ) (ht : t ∈ Ico 0 δ) :
      ‖F (f.run x t) - F y‖ ≤ M * (M*δ + ‖x-y‖) := by
    have hdx := (hm t (Ico_subset_Icc_self ht)).trans
      (mul_le_mul_of_nonneg_left ht.2.le (Nat.cast_nonneg M))
    have hu : ‖f.run x t‖ ≤ (R:ℝ)+1 := by
      linarith [norm_le_norm_sub_add (f.run x t) x,hd.speed]
    refine (hb.lip _ _ hu (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← sub_add_sub_cancel (f.run x t) x y]
    exact (norm_add_le _ _).trans (add_le_add_left hdx _)
  have hq := norm_image_sub_le_of_norm_deriv_le_segment' hdq hbq δ (right_mem_Icc.mpr hd.pos.le)
  rw [show q 0 = x by simp [q,f.start],sub_zero] at hq
  refine ⟨hl,?_⟩
  rw [show f.run x δ - w = ((q δ - x) + (x - y)) - (w - (y + δ • F y)) by
    unfold q; abel]
  refine (norm_sub_le_of_le ((norm_add_le _ _).trans (add_le_add_left hq _)) hw).trans ?_
  exact le_of_eq (by ring)

end Plane.Euler
