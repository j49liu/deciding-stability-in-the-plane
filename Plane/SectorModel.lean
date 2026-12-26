import Plane.DivideFactor
import Plane.SectorCriterion
import Plane.AlgebraicSeriesLocal
import Plane.OscMaximal
import Plane.Complete

/-!
# Complete representatives of sector dynamics

Multiply the primitive field by the squared radius. This preserves the
oriented arcs away from the equilibrium and places the finite endpoint
case under the same time convention as a singular primitive field.
-/
noncomputable section
namespace Plane.Sector
open Set Metric Filter Topology LocalFlow
open scoped ContDiff

structure Model (X : ℂ → ℂ) where
  F : ℂ → ℂ
  lip : LocallyLipschitz F
  zero : F 0 = 0
  eq : F =ᶠ[𝓝 0] X
  bounded : ∀ z, ‖F z‖ ≤ 1

variable {X : ℂ → ℂ}

theorem model (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) : Nonempty (Model X) := by
  have hb := ha.continuousAt.norm.tendsto.eventually
    (gt_mem_nhds (show ‖X 0‖ < 1 by simp [hz]))
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp (ha.eventually_analyticAt.and hb)
  let χ : ContDiffBump (0:ℂ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let q := (χ : ℂ → ℝ) • (id : ℂ → ℂ)
  let Y := X ∘ q
  have hq : ContDiff ℝ ∞ q := χ.contDiff.smul contDiff_id
  have hout (z : ℂ) (hz : r ≤ ‖z‖) : q z = 0 := by
    have he := χ.zero_of_le_dist (x := z) (by rw [dist_zero_right]; exact hz)
    simp [q,he]
  have hin (z : ℂ) (hz : ‖z‖ < r/2) : Y z = X z := by
    have he := χ.one_of_mem_closedBall (x := z) (mem_closedBall_zero_iff.mpr hz.le)
    simp [Y,q,he]
  have he : Y =ᶠ[𝓝 0] X := Metric.eventually_nhds_iff.mpr
    ⟨r/2,half_pos hr,fun z hz => hin z (by simpa using hz)⟩
  have hy : ContDiff ℝ ∞ Y := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    have hs : dist (q z) 0 < r := by
      rw [dist_zero_right]
      rcases lt_or_ge ‖z‖ r with hz|hz
      · change ‖χ z • z‖ < r
        rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt hz
      · rwa [hout z hz,norm_zero]
    exact (hu hs).1.contDiffAt.comp z hq.contDiffAt
  refine ⟨Y,(hy.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).locallyLipschitz,he.self_of_nhds.trans hz,he,?_⟩
  intro z
  apply le_of_lt
  apply (hu (y := q z) ?_).2
  rw [dist_zero_right]
  rcases lt_or_ge ‖z‖ r with h|h
  · change ‖χ z • z‖ < r
    rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt h
  · rwa [hout z h,norm_zero]

namespace Model
variable (M : Model X)

def flow := evolution_lip M.lip M.zero
def back := evolution_lip M.lip.neg (by simp [M.zero])

theorem reverses : M.flow.Reverses M.back := reverses_lip M.lip M.zero

theorem solves : M.flow.Solves M.F := evolution_solves_lip M.lip M.zero

theorem complete : M.flow.ForwardComplete := by
  intro x t ht
  obtain ⟨γ,hγ,hd⟩ := Radial.bounded_global M.F (L := 1) M.lip M.bounded x
  have hs : ODE.Solves M.F x γ :=
    ⟨hγ,fun t _ => (hd t).hasDerivWithinAt⟩
  exact ((realizes_lip M.lip M.zero).maximal _ _ hs t ht).1

theorem ls : M.flow.LS ↔ ODE.LS X := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp M.eq
  exact (realizes_lip M.lip M.zero).ls.trans
    (AlgebraicSeries.stability M.lip hr (fun _ h => he (by simpa using h))).1

end Model
end Plane.Sector
