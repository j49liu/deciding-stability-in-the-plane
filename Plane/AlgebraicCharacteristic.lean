import Plane.GermClassification
import Plane.Incoming

/-! # The isolated cases with a characteristic arc -/

namespace Plane.AlgebraicSeries
open Filter Set Topology LocalFlow Euler.Net

variable {F : ℂ → ℂ} {f b : Evolution ℂ}

theorem Characteristic.orbit (h : Characteristic F) (hf : ODE.Realizes f F) :
    ∃ x, x ≠ 0 ∧ f.Attracted x ∧ f.HasDirection x := by
  obtain ⟨γ,w,hw,ht,hd,hh⟩ := h
  obtain ⟨T,hT⟩ := eventually_atTop.mp hh
  let u (t : ℝ) := T+t
  have hu : Tendsto u atTop atTop := tendsto_atTop_add_const_left atTop T tendsto_id
  have hs : ODE.Solves F (γ T) (γ ∘ u) := by
    refine ⟨by simp [u],fun t ht => ?_⟩
    have he : HasDerivAt u 1 t := (hasDerivAt_id' t).const_add _
    have hh := (hT (u t) (le_add_of_nonneg_right ht)).2.scomp t he
    simpa only [Function.comp_apply,one_smul] using
      (hh.hasDerivWithinAt (s := Ici (0:ℝ)))
  refine ⟨_,(hT T le_rfl).1,(hf.basin _).mpr ⟨_,hs,ht.comp hu⟩,w,hw,?_⟩
  apply (hd.comp hu).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [Evolution.Directions,(hf.maximal _ _ hs t ht).2,Function.comp_apply]

theorem characteristic_iff (hr : f.Reverses b) (hd : f.Solves F) (hf : ODE.Realizes f F) :
    Characteristic F ↔ ∃ x, x ≠ 0 ∧ f.Attracted x ∧ f.HasDirection x := by
  refine ⟨fun h => h.orbit hf,?_⟩
  rintro ⟨x,hx,ht,hd'⟩
  exact of_not_not fun hn => absent hr hd hn x hx ht hd'

theorem outgoing (hl : LocallyLipschitz F) (hz : F 0 = 0)
    (ho : Characteristic (-F)) : ¬ ODE.LS F := by
  obtain ⟨x,hx,ht,_⟩ := ho.orbit (realizes_lip hl.neg (by simp [hz]))
  rw [← (realizes_lip hl hz).ls]
  exact (reverses_lip hl hz).unstable_of_backward_attraction hx ht

theorem incoming (hl : LocallyLipschitz F) (hz : F 0 = 0)
    (hi : Cycle.Isolated F) (ha : AnalyticAt ℝ F 0)
    (hc : Characteristic F) (hn : ¬ Characteristic (-F)) : ODE.LAS F := by
  obtain ⟨x,hx,ht,_⟩ := hc.orbit (realizes_lip hl hz)
  exact (Transverse.Incoming.criterion hl hz hi ha hx ht).2.mpr
    (absent (reverses_lip hl hz).symm (evolution_solves_lip hl.neg _) hn)

theorem nonisolated (hl : LocallyLipschitz F) (hi : ¬ Cycle.Isolated F) : ¬ ODE.LAS F := by
  rintro ⟨_,δ,hδ,h⟩
  refine hi ⟨δ,hδ,fun x hx hd he => ?_⟩
  obtain ⟨γ,hγ,ht⟩ := h x hd
  have hs : ODE.Solves F x (fun _ => x) :=
    ⟨rfl,fun t _ => by simpa [he] using hasDerivWithinAt_const t (Ici 0) x⟩
  have hu : Tendsto (fun _ : ℝ => x) atTop (𝓝 0) :=
    ht.congr' ((eventually_ge_atTop _).mono fun _ ht => hγ.unique hs hl ht)
  exact hx (tendsto_nhds_unique tendsto_const_nhds hu)

end Plane.AlgebraicSeries
