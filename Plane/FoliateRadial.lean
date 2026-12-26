import Plane.FoliateDefs

/-!
# The radial quadratic obstruction

A third exceptional factor annihilates the full quadratic tangential
row. In the vertical chart of the indicated order-one singularity the
two coefficients forced to agree are opposite and nonzero.
-/

noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet Finset

variable {A : Resolve.Jet} {s : Bool} {c : ℝ}

theorem radial (h : Leading 3 (numerator s c A)) :
    A (1,1) 0 = A (0,2) 1 := by
  have h₁ := congrFun (h.1 2 1 (by decide)) 1
  have h₂ := congrFun (h.1 2 2 (by decide)) 1
  have h₃ := congrFun (h.1 2 3 (by decide)) 1
  cases s <;> norm_num [numerator,pull,source,sign,first,second,
    sum_range_succ,Nat.choose] at h₁ h₂ h₃
  · linear_combination -h₂ - 3*c*h₃
  · linear_combination -h₁ + 2*c*h₂ - 3*c^2*h₃

theorem child_not_radial (ho : Resolve.Order A 1) (hc : Contact A false true 2)
    (hα : A (1,0) 0 = 0) :
    let B := child A true 0 1
    B (1,1) 0 ≠ B (0,2) 1 := by
  have hv : A (0,1) = 0 := by
    funext k
    fin_cases k
    · exact (hc.flag.mp rfl) 1
    · exact hc.low 1 (by decide)
  have hn : A (1,0) 1 ≠ 0 := by
    intro hh
    have hu : A (1,0) = 0 := by funext k; fin_cases k <;> assumption
    obtain ⟨⟨i,j⟩,he,hp⟩ := ho.hit
    change i+j = 1 at he
    rcases show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hp hv
    · exact hp hu
  intro B h
  norm_num [B,child,divide,numerator,pull,source,sign,first,second,
    sum_range_succ,Nat.choose] at h
  exact hn (by linarith)

end Plane.Foliate
