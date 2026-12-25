import Plane.FlowDerivative

/-!
# The maximal local flow of an autonomous C¹ vector field

An arc is a solution along the interval between zero and its terminal
time. Derivatives are two-sided, including at the endpoints. Uniqueness
fixes the terminal value, independently of the selected arc.
-/

open Set Filter Topology Metric

namespace Plane.LocalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x : E} {s t : ℝ} {γ η : ℝ → E}

structure Arc (F : E → E) (x : E) (t : ℝ) (γ : ℝ → E) : Prop where
  start : γ 0 = x
  solve : ∀ u ∈ uIcc (0:ℝ) t, HasDerivAt γ (F (γ u)) u

def Live (F : E → E) (x : E) (t : ℝ) := ∃ γ, Arc F x t γ

noncomputable def run (F : E → E) (x : E) (t : ℝ) : E := by
  classical
  exact if h : Live F x t then h.choose t else 0

theorem Arc.continuous (h : Arc F x t γ) : ContinuousOn γ (uIcc (0:ℝ) t) :=
  fun u hu => (h.solve u hu).continuousAt.continuousWithinAt

theorem Arc.restrict (h : Arc F x t γ) (hs : s ∈ uIcc (0:ℝ) t) :
    Arc F x s γ := ⟨h.start,fun _ hu => h.solve _ (uIcc_subset_uIcc_left hs hu)⟩

theorem Arc.unique (h : Arc F x t γ) (k : Arc F x t η) (hl : LocallyLipschitz F) :
    EqOn γ η (uIcc (0:ℝ) t) := by
  let K := γ '' uIcc 0 t ∪ η '' uIcc 0 t
  have hc : IsCompact K := (isCompact_uIcc.image_of_continuousOn h.continuous).union
    (isCompact_uIcc.image_of_continuousOn k.continuous)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hl.locallyLipschitzOn
  have hγ := h.solve
  have hη := k.solve
  have hγ' := h.continuous
  have hη' := k.continuous
  have hx := h.start.trans k.start.symm
  rcases le_total 0 t with ht | ht
  · unfold K at hL
    rw [uIcc_of_le ht] at hL hγ hη hγ' hη' ⊢
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
      (s := fun _ => γ '' Icc 0 t ∪ η '' Icc 0 t) (fun _ _ => hL)
      hγ' (fun _ hu => (hγ _ (Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (fun u hu => .inl ⟨u,Ico_subset_Icc_self hu,rfl⟩)
      hη' (fun _ hu => (hη _ (Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (fun u hu => .inr ⟨u,Ico_subset_Icc_self hu,rfl⟩) hx
  · unfold K at hL
    rw [uIcc_of_ge ht] at hL hγ hη hγ' hη' ⊢
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => F)
      (s := fun _ => γ '' Icc t 0 ∪ η '' Icc t 0) (fun _ _ => hL)
      hγ' (fun _ hu => (hγ _ (Ioc_subset_Icc_self hu)).hasDerivWithinAt)
      (fun u hu => .inl ⟨u,Ioc_subset_Icc_self hu,rfl⟩)
      hη' (fun _ hu => (hη _ (Ioc_subset_Icc_self hu)).hasDerivWithinAt)
      (fun u hu => .inr ⟨u,Ioc_subset_Icc_self hu,rfl⟩) hx

theorem Arc.value (h : Arc F x t γ) (hl : LocallyLipschitz F) : run F x t = γ t := by
  have hp : Live F x t := ⟨γ,h⟩
  unfold run
  rw [dite_eq_left hp]
  exact Arc.unique hp.choose_spec h hl right_mem_uIcc

theorem Arc.at_time (h : Arc F x t γ) (hl : LocallyLipschitz F)
    (hs : s ∈ uIcc (0:ℝ) t) : run F x s = γ s :=
  (h.restrict hs).value hl

theorem start_arc [CompleteSpace E] (hf : ContDiff ℝ 1 F) (x : E) :
    Live F x 0 := by
  obtain ⟨γ,hγ,ε,hε,hd⟩ := hf.contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
    (x₀ := x) 0
  exact ⟨γ,hγ,fun _ hu => hd _ (by simp at hu; subst_vars; simp [hε])⟩

theorem zero_arc (hz : F 0 = 0) (t : ℝ) : Arc F 0 t (fun _ => 0) :=
  ⟨rfl,fun u _ => by simpa [hz] using hasDerivAt_const u (0:E)⟩

theorem Arc.shift (h : Arc F x (s+t) γ) (hl : LocallyLipschitz F)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Arc F (run F x s) t (fun u => γ (s+u)) := by
  have hmem (u : ℝ) (hu : u ∈ uIcc 0 t) : s+u ∈ uIcc 0 (s+t) := by
    rw [uIcc_of_le ht] at hu
    exact mem_uIcc.mpr (.inl ⟨add_nonneg hs hu.1,add_le_add_right hu.2 s⟩)
  constructor
  · have he := h.at_time hl (hmem 0 left_mem_uIcc)
    simpa using he.symm
  · intro u hu
    exact (h.solve _ (hmem u hu)).comp_const_add s u


theorem Arc.glue (h : Arc F x s γ) (k : Arc F (γ s) t η)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : Live F x (s+t) := by
  let α (u : ℝ) := if u ≤ s then γ u else η (u-s)
  have left : EqOn α γ (Iic s) := fun _ hu => ite_eq_left hu
  have right : EqOn α (fun u => η (u-s)) (Ici s) := by
    intro u hu
    rcases (show s ≤ u from hu).eq_or_lt with he | he
    · subst u
      simp [α,k.start]
    · exact ite_eq_right he.not_ge
  refine ⟨α,(left (mem_Iic.mpr hs)).trans h.start,?_⟩
  intro u hu
  rw [uIcc_of_le (add_nonneg hs ht)] at hu
  have hleft (hle : u ≤ s) : HasDerivWithinAt α (F (α u)) (Iic s) u := by
    rw [left (mem_Iic.mpr hle)]
    exact (h.solve u (mem_uIcc.mpr (.inl ⟨hu.1,hle⟩))).hasDerivWithinAt.congr_of_mem
      left hle
  have hright (hle : s ≤ u) : HasDerivWithinAt α (F (α u)) (Ici s) u := by
    rw [right (mem_Ici.mpr hle)]
    have hmem : u-s ∈ uIcc 0 t := mem_uIcc.mpr (.inl
      ⟨sub_nonneg.mpr hle,by linarith [hu.2]⟩)
    exact ((k.solve _ hmem).comp_sub_const u s).hasDerivWithinAt.congr_of_mem
      right hle
  rcases lt_trichotomy u s with hlt | heq | hgt
  · exact (hleft hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · have hd := (hleft heq.le).union (hright heq.ge)
    rwa [Iic_union_Ici,hasDerivWithinAt_univ] at hd
  · exact (hright hgt.le).hasDerivAt (Ici_mem_nhds hgt)

theorem live_add (hl : LocallyLipschitz F) (x : E) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Live F x (s+t) ↔ Live F x s ∧ Live F (run F x s) t := by
  constructor
  · rintro ⟨γ,h⟩
    exact ⟨⟨γ,h.restrict (mem_uIcc.mpr (.inl ⟨hs,le_add_of_nonneg_right ht⟩))⟩,
      ⟨_,h.shift hl hs ht⟩⟩
  · rintro ⟨⟨γ,h⟩,⟨η,k⟩⟩
    rw [h.value hl] at k
    exact h.glue k hs ht

theorem evolve (hl : LocallyLipschitz F) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : Live F x (s+t)) :
    run F x (s+t) = run F (run F x s) t := by
  obtain ⟨γ,h⟩ := h
  rw [h.value hl,(h.shift hl hs ht).value hl]

end Plane.LocalFlow
