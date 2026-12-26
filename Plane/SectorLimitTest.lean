import Plane.SectorStatic

/-! # A tangency test expressed in the original field -/
noncomputable section
namespace Plane.Sector
open Set Filter Topology Metric

/-- Every limiting direction of the moving field annihilates every
local analytic equation of its zero set. -/
def Along (X : ℂ → ℂ) (z : ℂ) :=
  ∀ H : ℂ → ℝ, AnalyticAt ℝ H z →
    (∀ᶠ y in 𝓝 z, X y = 0 → H y = 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 z, |fderiv ℝ H z (X y)| ≤ ε * ‖X y‖

def Outward (X : ℂ → ℂ) := {y | 0 < inner ℝ y (X y)}

def Active (X : ℂ → ℂ) (z : ℂ) :=
  X z = 0 ∧ Along X z ∧ z ∈ closure (Outward X)

def ArmTest (X : ℂ → ℂ) := ∃ᶠ z in 𝓝[≠] (0:ℂ), Active X z

variable {X B : ℂ → ℂ} {z : ℂ} {c : ℂ → ℝ}

private theorem cancel (L : ℂ →L[ℝ] ℝ) (x : ℂ) {ε u : ℝ} (hu : u ≠ 0) :
    |L (u • x)| ≤ ε * ‖u • x‖ ↔ |L x| ≤ ε * ‖x‖ := by
  rw [map_smul,smul_eq_mul,abs_mul,norm_smul,Real.norm_eq_abs,mul_left_comm ε]
  exact mul_le_mul_iff_right₀ (abs_pos.mpr hu)

theorem Tangent.along (ht : Tangent X B z) (hc : ContinuousAt B z) (hn : B z ≠ 0)
    (he : ∀ᶠ y in 𝓝 z, X y = c y • B y) : Along X z := by
  intro H hH hh ε hε
  let L := fderiv ℝ H z
  have hl : ContinuousAt (fun y => |L (B y)|) z := (L.continuous.continuousAt.comp hc).abs
  have hp : |L (B z)| < ε * ‖B z‖ := by
    rw [show L (B z) = 0 from ht H hH hh,abs_zero]
    exact mul_pos hε (norm_pos_iff.mpr hn)
  filter_upwards [he,hl.tendsto.eventually_lt (hc.norm.const_mul ε).tendsto hp] with y hy h
  rw [hy]
  by_cases h₀ : c y = 0
  · simp [h₀]
  exact (cancel L (B y) h₀).mpr h.le

theorem Active.tangent (ht : Active X z) (hc : ContinuousAt B z)
    (he : ∀ᶠ y in 𝓝 z, X y = c y • B y) : Tangent X B z := by
  intro H hH hh
  let L := fderiv ℝ H z
  have hl : ContinuousAt (fun y => |L (B y)|) z := (L.continuous.continuousAt.comp hc).abs
  by_contra hn
  obtain ⟨ε,hε,hp⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi (0:ℝ))
    (a := 0))).and (show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε * ‖B z‖ < |L (B z)| from
      (((continuousAt_id.mul_const ‖B z‖).tendsto.eventually (gt_mem_nhds
        (show (0:ℝ) * ‖B z‖ < |L (B z)| by rw [zero_mul]; exact abs_pos.mpr hn))).filter_mono
        nhdsWithin_le_nhds))).exists
  have hb := (hc.norm.const_mul ε).tendsto.eventually_lt hl.tendsto hp
  obtain ⟨y,hy,hy₁,hy₂,hy₃⟩ := ((mem_closure_iff_frequently.mp ht.2.2).and_eventually
    (he.and (hb.and (ht.2.1 H hH hh ε hε)))).exists
  have hu : c y ≠ 0 := by
    intro h
    simp [Outward,hy₁,h] at hy
  rw [hy₁] at hy₃
  exact hy₂.not_ge ((cancel L (B y) hu).mp hy₃)

end Plane.Sector
