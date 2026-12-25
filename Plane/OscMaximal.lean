import Plane.OscDomain
import Plane.OscComplete
import Plane.Orbit

/-!
# Time reversal and integral-curve semantics of the maximal evolution
-/

open Filter Topology Set Metric

namespace Plane.LocalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x : E} {t : ℝ} {γ : ℝ → E}

theorem Arc.reverse (h : Arc F x t γ) (ht : 0 ≤ t) :
    Arc (-F) (γ t) t (fun u => γ (t-u)) := by
  refine ⟨by simp,?_⟩
  intro u hu
  rw [uIcc_of_le ht] at hu
  have hm : t-u ∈ uIcc 0 t := mem_uIcc.mpr
    (.inl ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩)
  have hd := (h.solve (t-u) hm).scomp u ((hasDerivAt_id' u).const_sub t)
  simpa [Function.comp_def] using hd

theorem undo (h : LocallyLipschitz F) (ht : 0 ≤ t) (hl : Live F x t) :
    Live (-F) (run F x t) t ∧ run (-F) (run F x t) t = x := by
  obtain ⟨γ,hγ⟩ := hl
  rw [hγ.value h]
  have he := hγ.reverse ht
  exact ⟨⟨_,he⟩,by rw [he.value h.neg,sub_self,hγ.start]⟩

variable [FiniteDimensional ℝ E] [HasContDiffBump E] [CompleteSpace E]

theorem reverses_lip (hf : LocallyLipschitz F) (hz : F 0 = 0) :
    Evolution.Reverses (evolution_lip hf hz)
      (evolution_lip (F := -F) hf.neg (by simp [hz])) := by
  constructor
  · exact fun _ _ ht hl => undo hf ht hl
  · intro x t ht hl
    have h := undo hf.neg ht (show Live (-F) x t from hl)
    rw [neg_neg] at h
    exact h

omit [FiniteDimensional ℝ E] [HasContDiffBump E] [CompleteSpace E] in
/-- Any integral curve of the field agrees with the maximal evolution
through every time at which the latter exists. -/
theorem agrees_on_lip (hf : LocallyLipschitz F) (hγ : ODE.Solves F x γ)
    (ht : 0 ≤ t) (hl : Live F x t) : run F x t = γ t := by
  obtain ⟨η,hη⟩ := hl
  have hη' := hη.continuous
  have hηd := hη.solve
  rw [uIcc_of_le ht] at hη' hηd
  have hγ' : ContinuousOn γ (Icc 0 t) := hγ.2.continuousOn.mono Icc_subset_Ici_self
  let S := η '' Icc 0 t ∪ γ '' Icc 0 t
  have hc : IsCompact S := (isCompact_Icc.image_of_continuousOn hη').union
    (isCompact_Icc.image_of_continuousOn hγ')
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hf.locallyLipschitzOn
  rw [hη.value hf]
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
    (s := fun _ => S) (fun _ _ => hK)
    hη' (fun u hu => (hηd _ (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (fun u hu => .inl ⟨u,Ico_subset_Icc_self hu,rfl⟩)
    hγ' (fun u hu => (hγ.2 u hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun u hu => .inr ⟨u,Ico_subset_Icc_self hu,rfl⟩)
    (hη.start.trans hγ.1.symm) (right_mem_Icc.mpr ht)

theorem realizes_lip (hf : LocallyLipschitz F) (hz : F 0 = 0) :
    ODE.Realizes (evolution_lip hf hz) F := by
  constructor
  · intro x h
    exact ⟨(evolution_lip hf hz).start x,fun t ht => (solves_lip hf (h _ ht)).hasDerivWithinAt⟩
  · intro x γ hγ t ht
    have hc : ContinuousOn γ (Icc 0 t) := hγ.2.continuousOn.mono Icc_subset_Ici_self
    obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
    have hl : (evolution_lip hf hz).live x t := by
      refine Evolution.live_of_finite_bound (R := B) ht ?_
      intro u hu hlu
      change ‖run F x u‖ ≤ B
      rw [agrees_on_lip hf hγ hu.1 hlu]
      exact hB _ ⟨u,hu,rfl⟩
    exact ⟨hl,agrees_on_lip hf hγ ht hl⟩

theorem reverses (hf : ContDiff ℝ 1 F) (hz : F 0 = 0) :
    Evolution.Reverses (evolution hf hz)
      (evolution (F := -F) hf.neg (by simp [hz])) :=
  reverses_lip hf.locallyLipschitz hz

omit [FiniteDimensional ℝ E] [HasContDiffBump E] [CompleteSpace E] in
theorem agrees_on (hf : ContDiff ℝ 1 F) (hγ : ODE.Solves F x γ)
    (ht : 0 ≤ t) (hl : Live F x t) : run F x t = γ t :=
  agrees_on_lip hf.locallyLipschitz hγ ht hl

theorem realizes (hf : ContDiff ℝ 1 F) (hz : F 0 = 0) :
    ODE.Realizes (evolution hf hz) F :=
  realizes_lip hf.locallyLipschitz hz

end Plane.LocalFlow
