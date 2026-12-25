import Plane.Horizontal

/-! # The final change controls stability
Each stage t has a distinct odd x exponent. A strict drop in the
remaining budget makes the most recent y exponent strictly smallest.
-/
noncomputable section
namespace Plane.Horizontal
open Plane.ODE Filter Topology Set

def a (t : ℕ) := 2*t+1
def b (r : ℕ → ℕ) (t : ℕ) := 2*(r t+1)
def scalar (g : ℕ → Bool) (r : ℕ → ℕ) (t : ℕ) :=
  (if g (t+1) then (-1:ℝ) else 1) / ((a t + b r t).factorial : ℝ)

variable (s : Finset ℕ) (g : ℕ → Bool) (r : ℕ → ℕ)

def value (z : Pt) := ∑ t ∈ s, scalar g r t * z.1^a t * z.2^b r t
def quotient (m : ℕ) (z : Pt) := ∑ t ∈ s,
    scalar g r t * z.1^a t * z.2^(b r t - b r m)

theorem lip (y : ℝ) : LocallyLipschitz (slice (value s g r) y) := by
  suffices ContDiff ℝ 1 (slice (value s g r) y) from this.locallyLipschitz
  unfold slice value
  fun_prop

theorem continuous_q (m : ℕ) : Continuous (quotient s g r m) := by
  unfold quotient
  fun_prop

theorem reflection (x y : ℝ) : value s g r (-x,y) = -value s g r (x,y) := by
  simp [value,a,pow_succ,pow_mul]

variable {s r} {m : ℕ}
variable (hr : StrictAntiOn r (↑s : Set ℕ)) (hm : m ∈ s) (hl : ∀ i ∈ s, i ≤ m)

include hr hm hl

theorem factor (x y : ℝ) :
    value s g r (x,y) = quotient s g r m (x,y) * y^b r m := by
  rw [quotient,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hle := hr.antitoneOn hi hm (hl i hi)
  have hb : b r m ≤ b r i := by unfold b; omega
  dsimp
  rw [mul_assoc _ _ (y^b r m),← pow_add,Nat.sub_add_cancel hb]

theorem axis (x : ℝ) : quotient s g r m (x,0) = scalar g r m * x^a m := by
  unfold quotient
  rw [Finset.sum_eq_single_of_mem m hm]
  · simp
  · intro i hi hne
    have hh := hr hi hm (lt_of_le_of_ne (hl i hi) hne)
    have hb : b r i - b r m ≠ 0 := by unfold b; omega
    simp [hb]

theorem last_sign : LS (field (value s g r)) ↔ g (m+1) = true := by
  have he := factor g hr hm hl
  have h₀ := axis g hr hm hl
  have hc := continuous_q s g r m
  cases h : g (m+1) with
  | true =>
    refine iff_of_true (inward (lip _ _ _) ?_) rfl
    intro x hx
    have hq : quotient s g r m (x,0) < 0 := by
      rw [h₀,scalar,ite_eq_left h]
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity))
        (by positivity)
    have ht : Tendsto (fun y => quotient s g r m (x,y)) (𝓝 0) (𝓝 (quotient s g r m (x,0))) :=
      (hc.comp (continuous_const.prodMk continuous_id)).tendsto _
    filter_upwards [ht.eventually (gt_mem_nhds hq)] with y hy
    rw [reflection,he,b,pow_mul]
    have hn := mul_nonpos_of_nonpos_of_nonneg hy.le (pow_nonneg (sq_nonneg y) (r m+1))
    exact ⟨neg_nonneg.mpr hn,hn⟩
  | false =>
    refine iff_of_false (outward (lip _ _ _) ?_) (by decide)
    intro x hx _
    have hs : Icc x 1 ×ˢ ({0}:Set ℝ) ⊆ {p | 0 < quotient s g r m p} := by
      rintro ⟨u,v⟩ ⟨hu,hv⟩
      have hu' : 0 < u := hx.trans_le hu.1
      change v = 0 at hv
      change 0 < quotient s g r m (u,v)
      rw [hv,h₀,scalar,h]
      simp only [Bool.false_eq_true,ite_false]
      positivity
    obtain ⟨u,v,_,hv,hu,hz,hh⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
      (isOpen_lt continuous_const hc) hs
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hv.mem_nhds (hz rfl))] with y hy hy'
    intro z hzx
    have hy0 : 0 < y := hy
    rw [he]
    exact mul_pos (hh (show (z,y) ∈ u ×ˢ v from ⟨hu hzx,hy'⟩)) (by positivity)

omit hr hm hl in
theorem empty : LS (field (value ∅ g r)) := by
  apply inward (lip _ _ _)
  simp [value]

end Plane.Horizontal
