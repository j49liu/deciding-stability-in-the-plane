import Plane.FlowDefs
import Scalar.Phase

/-! # Stability in terms of integral curves
No total-flow assumption is made. -/
open Set Filter Topology

namespace Plane.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Solves (F : E → E) (x : E) (γ : ℝ → E) :=
  γ 0 = x ∧ IsIntegralCurveOn γ (fun _ => F) (Ici 0)

def LS (F : E → E) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ < δ →
    (∃ γ, Solves F x γ) ∧ ∀ γ, Solves F x γ → ∀ t, 0 ≤ t → ‖γ t‖ < ε

def Basin (F : E → E) (x : E) :=
  ∃ γ, Solves F x γ ∧ Tendsto γ atTop (𝓝 0)

def LAS (F : E → E) :=
  LS F ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ < δ → Basin F x

def GAS (F : E → E) := LS F ∧ ∀ x, Basin F x

variable {F : E → E} {x : E} {γ η : ℝ → E}

/-- Uniqueness only requires a Lipschitz constant on the two compact arcs. -/
theorem Solves.unique (h : Solves F x γ) (k : Solves F x η)
    (hf : LocallyLipschitz F) : EqOn γ η (Ici 0) := by
  intro t ht
  have hc : ContinuousOn γ (Icc 0 t) := h.2.continuousOn.mono Icc_subset_Ici_self
  have hd : ContinuousOn η (Icc 0 t) := k.2.continuousOn.mono Icc_subset_Ici_self
  let S := γ '' Icc 0 t ∪ η '' Icc 0 t
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hc).union
    (isCompact_Icc.image_of_continuousOn hd)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hf.locallyLipschitzOn
  have hu := ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
    (s := fun _ => S) (K := K) (fun _ _ => hK)
    hc (fun r hr => (h.2 r hr.1).mono (Ici_subset_Ici.mpr hr.1))
    (fun r hr => Or.inl ⟨r,Ico_subset_Icc_self hr,rfl⟩)
    hd (fun r hr => (k.2 r hr.1).mono (Ici_subset_Ici.mpr hr.1))
    (fun r hr => Or.inr ⟨r,Ico_subset_Icc_self hr,rfl⟩) (h.1.trans k.1.symm)
  exact hu (right_mem_Icc.mpr ht)

/-- A partial evolution represents the forward solutions of the ODE. -/
structure Realizes (f : Evolution E) (F : E → E) : Prop where
  solve : ∀ x, (∀ t, 0 ≤ t → f.live x t) → Solves F x (f.run x)
  maximal : ∀ x γ, Solves F x γ → ∀ t, 0 ≤ t → f.live x t ∧ f.run x t = γ t

namespace Realizes
variable {f : Evolution E} (h : Realizes f F)
include h

theorem ls : f.LS ↔ LS F := by
  constructor
  · intro hs ε hε
    obtain ⟨δ,hδ,hb⟩ := hs ε hε
    refine ⟨δ,hδ,fun x hx => ⟨⟨_,h.solve x fun t ht => (hb x hx t ht).1⟩,?_⟩⟩
    intro γ hγ t ht
    rw [← (h.maximal x γ hγ t ht).2]
    exact (hb x hx t ht).2
  · intro hs ε hε
    obtain ⟨δ,hδ,hb⟩ := hs ε hε
    refine ⟨δ,hδ,fun x hx t ht => ?_⟩
    obtain ⟨γ,hγ⟩ := (hb x hx).1
    exact ⟨(h.maximal x γ hγ t ht).1, by
      rw [(h.maximal x γ hγ t ht).2]
      exact (hb x hx).2 γ hγ t ht⟩

theorem basin (x : E) : f.Attracted x ↔ Basin F x := by
  constructor
  · exact fun hx => ⟨_,h.solve x hx.1,hx.2⟩
  · rintro ⟨γ,hγ,ht⟩
    exact ⟨fun t ht => (h.maximal x γ hγ t ht).1,ht.congr'
      ((eventually_ge_atTop (0:ℝ)).mono fun t h' => (h.maximal x γ hγ t h').2.symm)⟩

theorem las : f.LAS ↔ LAS F := by simp only [Evolution.LAS,LAS,h.ls,h.basin]
theorem gas : f.GAS ↔ GAS F := by simp only [Evolution.GAS,GAS,h.ls,h.basin]

end Realizes
end Plane.ODE
