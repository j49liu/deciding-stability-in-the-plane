import Plane.FoliateLift
import Plane.FoliateTree

/-!
# Propagation of a side or quadrant

A finite nonzero slope fixes the sign of y/x. At slope zero that sign
is the side of the retained component. In the vertical chart x and y
exchange roles. These rules depend on the sign of the slope only.
-/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries Resolve Filter Topology BlowupLift
open BlowupJet (sign sign_ne orientation)

def region (b i j : Bool) (w : ℂ) :=
  0 < sign i * w.re ∧ (b = true → 0 < sign j * w.im)

def compatible (b i j s : Bool) (c : ℝ) (u : Bool) :=
  if s then b = true → 0 < sign j * sign u
  else 0 < sign i * sign u ∧ (b = true → c ≠ 0 → 0 < sign j * sign u * c)

def retained (i j s u : Bool) := xor (if s then i else j) u

private theorem sign_mul (i u : Bool) : sign (xor i u) = sign i * sign u := by
  cases i <;> cases u <;> norm_num [sign]

private theorem substitute {u x : ℝ} (h : 0 < u * x) (r : ℝ) :
    0 < r * x ↔ 0 < r * u := by
  rcases mul_pos_iff.mp h with ⟨hu,hx⟩|⟨hu,hx⟩
  · simp [hu,hx]
  simp [mul_pos_iff,hu,hx,hu.not_gt,hx.not_gt]

private theorem substitute_pair {u x : ℝ} (h : 0 < u * x) (r y : ℝ) :
    0 < r * (x * y) ↔ 0 < r * u * y := by
  rw [mul_comm x y,← mul_assoc,substitute h,mul_right_comm]

variable {b i j s u : Bool} {c r : ℝ} {A : Jet} {F : Pt → Pt}

theorem projected_region (hc : s = true → c = 0) :
    ∀ᶠ w in 𝓝 (0:ℂ), projected s c u (region b i j) w ↔
      compatible b i j s c u ∧ region (old b s c) u (retained i j s u) w := by
  have he : ∀ᶠ w in 𝓝 (0:ℂ), c ≠ 0 → 0 < c * (w.im + c) := by
    by_cases hz : c = 0
    · simp [hz]
    have ht : ContinuousAt (fun w : ℂ => c * (w.im + c)) 0 := by fun_prop
    exact (ht.tendsto.eventually (lt_mem_nhds (by simpa using mul_self_pos.mpr hz))).mono
      fun w hw _ => hw
  filter_upwards [he] with w hw
  unfold projected region
  by_cases hx : 0 < sign u * w.re
  · cases s
    · change _ ∧ 0 < sign i * w.re ∧ (b = true → 0 < sign j * (w.re * (w.im+c))) ↔ _
      rw [substitute hx (sign i),substitute_pair hx]
      by_cases hz : c = 0
      · simp [compatible,old,retained,hx,hz,sign_mul]
      rw [substitute (hw hz) (sign j * sign u)]
      simp [compatible,old,retained,hx,hz]
    · have hz := hc rfl
      change _ ∧ 0 < sign i * (w.re * (w.im+c)) ∧ (b = true → 0 < sign j * w.re) ↔ _
      rw [substitute_pair hx,substitute hx (sign j)]
      simp [compatible,old,retained,hx,hz,sign_mul,and_comm]
  simp [hx]

theorem incoming_projected (hc : s = true → c = 0) :
    Incoming F r (projected s c u (region b i j)) ↔
      compatible b i j s c u ∧ Incoming F r (region (old b s c) u (retained i j s u)) := by
  constructor
  · rintro ⟨z,a,hz,hd,hr⟩
    have he := hz.limit.eventually (projected_region (b := b) (i := i) (j := j) (u := u) hc)
    obtain ⟨_,ht,hh⟩ := (he.and hr).exists
    refine ⟨(ht.mp hh.2).1,z,a,hz,hd,?_⟩
    exact (he.and hr).mono fun _ h => ⟨h.2.1,(h.1.mp h.2.2).2⟩
  rintro ⟨hh,z,a,hz,hd,hr⟩
  have he := hz.limit.eventually (projected_region (b := b) (i := i) (j := j) (u := u) hc)
  exact ⟨z,a,hz,hd,(he.and hr).mono fun _ h => ⟨h.2.1,h.1.mpr ⟨hh,h.2.2⟩⟩⟩

theorem region_step {n : Bool → ℝ → ℕ} {H : Bool → ℝ → Pt → Pt}
    (hf : Expansion A F) (hs : ∀ s c, Step A F s c (n s c) (H s c)) :
    Incoming F r (region b i j) ↔ ∃ s c, (s = true → c = 0) ∧ ∃ u,
      compatible b i j s c u ∧ Incoming (H s c) (r * orientation s u (n s c))
        (region (old b s c) u (retained i j s u)) := by
  rw [incoming_step hf hs]
  constructor
  · rintro ⟨s,c,hc,u,hu⟩
    exact ⟨s,c,hc,u,(incoming_projected hc).mp hu⟩
  rintro ⟨s,c,hc,u,hu⟩
  exact ⟨s,c,hc,u,(incoming_projected hc).mpr hu⟩

theorem root_step {n : Bool → ℝ → ℕ} {H : Bool → ℝ → Pt → Pt}
    (hf : Expansion A F) (hz : F 0 = 0) (hs : ∀ s c, Step A F s c (n s c) (H s c)) :
    Characteristic (complexify F) ↔ ∃ s c, (s = true → c = 0) ∧ ∃ u,
      Incoming (H s c) (orientation s u (n s c)) (region false u false) := by
  rw [incoming_iff hf hz,incoming_step hf hs]
  have he (s : Bool) (c : ℝ) (u : Bool) :
      projected s c u (fun _ => True) = region false u false := by
    funext w
    simp [projected,region]
  simp only [he,one_mul]

end Plane.Foliate
