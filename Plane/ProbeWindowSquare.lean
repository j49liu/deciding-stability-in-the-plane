import Plane.ProbeWindowDefs

/-!
# Signed interpolation on the unit square

The horizontal coordinate covers the segment even if the endpoints
are reversed or coincide. The second coordinate covers time either
on the whole arc or on the shorter return window.
-/
noncomputable section
namespace Plane.Probe.Window
open Euler.Net Scalar.Numeric Set

variable {c : Tuple} {x : Pt}

theorem u_mem (hx : ‖x‖ ≤ 1) : u x ∈ Icc (0:ℝ) 1 := by
  rw [norm_point,max_le_iff] at hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx.2
  unfold u
  exact ⟨by linarith,by linarith⟩

private theorem affine {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (a b : ℝ) :
    v*(b-a)+a ∈ uIcc a b := by
  rw [mem_uIcc]
  rcases le_total a b with h|h
  · left
    have h₀ := mul_nonneg hv.1 (sub_nonneg.mpr h)
    have h₁ := mul_le_of_le_one_left (sub_nonneg.mpr h) hv.2
    constructor <;> linarith
  · right
    have h₀ := mul_nonneg hv.1 (sub_nonneg.mpr h)
    have h₁ := mul_le_of_le_one_left (sub_nonneg.mpr h) hv.2
    constructor <;> linarith

theorem r_mem (c : Tuple) (hx : ‖x‖ ≤ 1) : r c x ∈ uIcc (p c) (q c) := by
  rw [norm_point,max_le_iff] at hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx.1
  exact affine ⟨by linarith,by linarith⟩ _ _

theorem t_mem (hc : Guard c) (hx : ‖x‖ ≤ 1) : t c x ∈ Icc (a c) (b c) := by
  rw [t,add_comm,← uIcc_of_le hc.2.le]
  exact affine (u_mem hx) _ _

theorem s_mem (hc : Guard c) (hx : ‖x‖ ≤ 1) : s c x ∈ Icc 0 (b c) := by
  have hb := (hc.1.trans hc.2).le
  exact ⟨mul_nonneg (u_mem hx).1 hb,mul_le_of_le_one_left hb (u_mem hx).2⟩

private theorem horizontal {w : ℝ} (hw : w ∈ uIcc (p c) (q c)) :
    ∃ y : ℝ, |y| ≤ 1 ∧ (y+1)/2*(q c - p c)+p c = w := by
  let g (y : ℝ) := (y+1)/2*(q c-p c)+p c
  have hg : Continuous g := by unfold g; fun_prop
  have h : w ∈ uIcc (g (-1)) (g 1) := by
    rw [show g (-1) = p c by unfold g; ring,show g 1 = q c by unfold g; ring]
    exact hw
  obtain ⟨y,hy,he⟩ := intermediate_value_uIcc hg.continuousOn h
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy
  exact ⟨y,abs_le.mpr hy,he⟩

theorem window_cover {w v : ℝ} (hw : w ∈ uIcc (p c) (q c))
    (hv : v ∈ Icc (a c) (b c)) :
    ∃ x : Pt, ‖x‖ ≤ 1 ∧ r c x = w ∧ t c x = v := by
  obtain ⟨y,hy,he⟩ := horizontal hw
  let g (z : ℝ) := a c + (z+1)/2*(b c-a c)
  have hg : Continuous g := by unfold g; fun_prop
  have h : v ∈ Icc (g (-1)) (g 1) := by
    rw [show g (-1) = a c by unfold g; ring,show g 1 = b c by unfold g; ring]
    exact hv
  obtain ⟨z,hz,he'⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hg.continuousOn h
  exact ⟨![y,z],by rw [norm_point]; exact max_le hy (abs_le.mpr hz),he,he'⟩

theorem arc_cover {w v : ℝ} (hw : w ∈ uIcc (p c) (q c)) (hv : v ∈ Icc 0 (b c)) :
    ∃ x : Pt, ‖x‖ ≤ 1 ∧ r c x = w ∧ s c x = v := by
  obtain ⟨y,hy,he⟩ := horizontal hw
  let g (z : ℝ) := (z+1)/2*b c
  have hg : Continuous g := by unfold g; fun_prop
  have h : v ∈ Icc (g (-1)) (g 1) := by
    rw [show g (-1) = 0 by unfold g; ring,show g 1 = b c by unfold g; ring]
    exact hv
  obtain ⟨z,hz,he'⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hg.continuousOn h
  exact ⟨![y,z],by rw [norm_point]; exact max_le hy (abs_le.mpr hz),he,he'⟩

end Plane.Probe.Window
