import Plane.PoleProjectPrepare
import Plane.PoleProjectMargin
import Plane.PoleProjectEnum

/-! # Equivalence of real and algebraic nonvanishing on a punctured strip -/
noncomputable section
namespace Plane.Isolates.Level.Project
open Set Foliate.Grid

variable {p : Code}

theorem Certificate.sound (h : Certificate p) :
    ∀ t : ℝ, t ≠ 0 → ∀ u ∈ unit, run p t u ≠ 0 := by
  obtain ⟨q,d,n,A,B,r,L,w,hq,hb,hr,hw,hf⟩ := h
  intro t ht u hu hz
  obtain ⟨x,⟨i,hi,rfl⟩,hs⟩ := hw.sample t
  have hx : read i ≠ 0 := by
    by_cases he : t = read i
    · exact he ▸ ht
    exact hs.symm.nz (Ne.symm he)
  have hv := transport hb hr hs ((hf i hi).resolve_left hx) u hu
  exact pow_ne_zero n hv ((hq t u).trans (by rw [hz,zero_mul]))

theorem Safe.certificate (h : Safe p) : Certificate p := by
  obtain ⟨q,d,n,hs,hq,hv⟩ := h.reduce
  obtain ⟨A,B,r,L,hb,hr⟩ := hq.project hs
  obtain ⟨w,hw⟩ := exists_full L
  refine ⟨q,d,n,A,B,r,L,w,hv,hb,hr,hw,fun i _ => or_iff_not_imp_left.mpr ?_⟩
  intro hi
  exact fiber_alg q i (hq _ hi (read_alg i))

theorem real_iff (p : Code) :
    (∀ t : ℝ, t ≠ 0 → ∀ u ∈ unit, run p t u ≠ 0) ↔ Safe p :=
  ⟨fun h t ht _ u hu _ => h t ht u hu,fun h => h.certificate.sound⟩

end Plane.Isolates.Level.Project
