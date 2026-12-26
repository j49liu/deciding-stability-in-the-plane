import Plane.ChooseRayTurn
import Plane.RotationSection
import Plane.ReturnLocal

/-! # Centers and isolation of periodic orbits under a change of orientation -/

namespace Plane.ChooseRay
open Evolution Return Return.Predictor Set

variable {f : Evolution ℂ} {s : Bool} {C : Set ℂ}

theorem turn_returns (s : Bool) (f : Evolution ℂ) (x : ℂ) :
    (turn s f).Returns x ↔ f.Returns (mirror s x) := by
  constructor
  · rintro ⟨T,hT,hl,he⟩
    refine ⟨T,hT,hl,?_⟩
    simpa [turn] using congrArg (mirror s) he
  · rintro ⟨T,hT,hl,he⟩
    exact ⟨T,hT,hl,by simp [turn,he]⟩

theorem turn_center (s : Bool) (f : Evolution ℂ) :
    Rotation.Center (turn s f) ↔ Rotation.Center f := by
  simp only [Rotation.Center,turn_returns]
  constructor <;> rintro ⟨δ,hδ,h⟩ <;> refine ⟨δ,hδ,fun x hx hr => ?_⟩ <;>
    simpa using h (mirror s x) (by simpa using hx) (by simpa using hr)

theorem turn_orbit (s : Bool) (f : Evolution ℂ) (x : ℂ) :
    mirror s ⁻¹' orbit (turn s f) x = orbit f (mirror s x) := by
  ext y
  change (∃ t, 0 ≤ t ∧ f.live (mirror s x) t ∧ mirror s (f.run (mirror s x) t) = mirror s y) ↔ _
  simp only [(mirror s).injective.eq_iff]
  rfl

private theorem double (s : Bool) (C : Set ℂ) : mirror s ⁻¹' (mirror s ⁻¹' C) = C := by
  ext x
  simp

theorem turn_periodic (s : Bool) (f : Evolution ℂ) (C : Set ℂ) :
    Periodic (turn s f) C ↔ Periodic f (mirror s ⁻¹' C) := by
  constructor
  · rintro ⟨x,hx,ht,rfl⟩
    exact ⟨mirror s x,(map_ne_zero_iff _ (mirror s).injective).mpr hx,
      (turn_returns _ _ _).mp ht,turn_orbit _ _ _⟩
  rintro ⟨x,hx,ht,he⟩
  refine ⟨mirror s x,(map_ne_zero_iff _ (mirror s).injective).mpr hx,
    by simpa [turn_returns] using ht,?_⟩
  have h : mirror s ⁻¹' C = mirror s ⁻¹' orbit (turn s f) (mirror s x) := by
    rw [turn_orbit,mirror_mirror,he]
  rw [← double s C,h,double]

theorem turn_limit (s : Bool) (h : C ∈ LimitCycles (turn s f)) :
    mirror s ⁻¹' C ∈ LimitCycles f := by
  obtain ⟨hp,V,hV,hCV,hu⟩ := h
  refine ⟨(turn_periodic _ _ _).mp hp,mirror s ⁻¹' V,hV.preimage (mirror s).continuous,
    preimage_mono hCV,fun D hD hd => ?_⟩
  have he : mirror s ⁻¹' D = C := hu _ ((turn_periodic _ _ _).mpr (by rwa [double]))
    (fun y hy => by simpa using hd hy)
  rw [← he,double]

theorem turn_noSmall (s : Bool) (h : NoSmallIsolated f) : NoSmallIsolated (turn s f) := by
  obtain ⟨ε,hε,h⟩ := h
  refine ⟨ε,hε,fun C hC hsub => h _ (turn_limit _ hC) ?_⟩
  intro x hx
  have hh := hsub (show mirror s x ∈ C from hx)
  simpa using hh

end Plane.ChooseRay
