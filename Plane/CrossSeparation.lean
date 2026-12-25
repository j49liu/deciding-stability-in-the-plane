import Plane.CrossRound
import Plane.CrossNestRoots

/-! Expansion for two low values with the same rounded tuple. -/
noncomputable section
namespace Plane.Cross
open Scalar
open Real Nest Filter Topology

variable {ι : Type} [Fintype ι] {F : ℕ → (Option ι → ℝ) → ℝ} {D L e : ℕ}

theorem low_box (s : Scale F D L) {t : ℝ} (ht : height F D L e t ≤ 2) :
    (L:ℝ) + e ≤ t ∧ (∀ i, |path ι D t i| ≤ t) ∧
    ∀ i ≤ len ι, |step D i t| ≤ 10*t := by
  have h := nonneg F e (pack L (path ι D t))
  unfold height at ht
  have hb := box s.large (show score F e (pack L (path ι D t)) ≤ 3 by
    linarith [sq_nonneg (step D (len ι) t)])
  rw [path_zero] at hb
  have ht' : 100 ≤ t := by linarith [s.large,hb.1,Nat.cast_nonneg (α := ℝ) e]
  refine ⟨hb.1,hb.2, fun i hi => ?_⟩
  rcases hi.eq_or_lt with rfl|hi
  · apply abs_le_of_sq_le_sq _ (by linarith)
    nlinarith
  · obtain ⟨j,rfl⟩ := rank_exists _ hi
    exact (hb.2 j).trans (by linarith)

def Close (L e D : ℕ) (k : ι → ℕ) (t : ℝ) := ‖path ι D t - Target L e k‖ ≤ 1/2

theorem close_eq {v : ℝ} {k l : ι → ℕ} (hk : Close L e D k v)
    (hl : Close L e D l v) : k = l := by
  have hb : ‖Target L e k - Target L e l‖ ≤ 1 := by
    have h := norm_sub_le_norm_sub_add_norm_sub (Target L e k) (path ι D v) (Target L e l)
    rw [norm_sub_rev (Target L e k) (path ι D v)] at h
    unfold Close at hk hl
    linarith
  funext i
  have h := (norm_le_pi_norm (Target L e k - Target L e l) (some (some i))).trans hb
  rw [Real.norm_eq_abs,abs_le] at h
  change -1 ≤ π*k i-π*l i ∧ π*k i-π*l i ≤ 1 at h
  rcases lt_trichotomy (k i) (l i) with hh|hh|hh
  · have ht : (k i:ℝ)+1 ≤ l i := by exact_mod_cast hh
    linarith [mul_le_mul_of_nonneg_left ht pi_pos.le,pi_gt_three]
  · exact hh
  · have ht : (l i:ℝ)+1 ≤ k i := by exact_mod_cast hh
    linarith [mul_le_mul_of_nonneg_left ht pi_pos.le,pi_gt_three]

theorem low_separation (s : Scale F D L)
    {k : ι → ℕ} {v w : ℝ} (hv' : Close L e D k v) (hw' : Close L e D k w)
    (hv : height F D L e v ≤ 2) (hw : height F D L e w ≤ 2) :
    let u := step D (len ι)
    let H := height F D L e
    |v-w| ≤ |u v-u w| ∧ |(H v-u v^2)-(H w-u w^2)| ≤ (1/4)*|u v-u w| := by
  have hv' (i) := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mp hv' i
  have hw' (i) := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mp hw' i
  simp only [Real.norm_eq_abs,Pi.sub_apply] at hv' hw'
  have hclose (i : Slots ι) : |path ι D v i - path ι D w i| ≤ 1 := by
    have h₁ := abs_le.mp (hv' i)
    have h₂ := abs_le.mp (hw' i)
    rw [abs_le]
    constructor <;> linarith
  have hvw : |v-w| ≤ 1 := hclose none
  obtain ⟨he,hb,hv₀⟩ := low_box s hv
  obtain ⟨-,hw₀,-⟩ := low_box s hw
  have hLv : (L:ℝ) ≤ v := by linarith [Nat.cast_nonneg (α := ℝ) e]
  have hv₁ : 100 ≤ v := s.large.trans hLv
  have hv₂ : 0 < v := by linarith
  have hv₃ : (L:ℝ) ≤ 4*v := by linarith
  have hdiff := s.expansion v hLv w (len ι) (hvw.trans (by norm_num))
    (fun i hi => by obtain ⟨j,rfl⟩ := rank_exists _ hi; exact hclose j) hv₀
  let r := |step D (len ι) v - step D (len ι) w|
  have hr : 0 ≤ r := abs_nonneg _
  have hd (i : Slots ι) : |path ι D v i - path ι D w i| ≤ 8 / v^D * r :=
    hdiff _ (rank_lt i)
  have ha : 8 / v^D ≤ 1 := by
    have h := le_mul_of_one_le_right (show 0 ≤ 8 / v^D by positivity)
      (show 1 ≤ v by linarith)
    linarith [s.power v hLv]
  constructor
  · exact (hd none).trans (mul_le_of_le_one_left hr ha)
  · dsimp only [height]
    rw [add_sub_cancel_right,add_sub_cancel_right]
    have hg := s.growth v hLv e (by linarith [s.large])
      (pack L (path ι D v)) (pack L (path ι D w))
      (pack_bound hv₃ fun i => (hb i).trans (by linarith))
      (pack_bound hv₃ fun i => (hw₀ i).trans (by linarith [(abs_le.mp hvw).1]))
      r hr (pack_dist (by positivity) hd)
    refine hg.trans ?_
    change r / (4*v) ≤ 1/4 * r
    rw [div_le_iff₀ (by positivity)]
    nlinarith

end Plane.Cross
