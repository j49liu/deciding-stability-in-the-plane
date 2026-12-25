import Plane.DepartureStrip

/-!
# Sufficiency of the strip signs for departure

The trajectory is an actual solution for all negative times. No global
existence assumption on either time direction is needed. The conditions
on the barrier encode the sign of the effective transverse eigenvalue.
-/

noncomputable section
namespace Plane.Departure.Strip
open Set Metric Filter Topology Evolution LocalFlow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Strip E) {F : E → E} {β : ℝ} {f b : Evolution E}

def Signed (F : E → E) (β : ℝ) :=
  ∀ z ∈ S.K, 0 < S.X z → S.g z = 0 →
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt S.g L z ∧ 0 < β * L (F z)

theorem trap (hr : Reverses f b) (hf : Euler.Traces f F) (hb : Euler.Traces b (-F))
    (hc : Continuous F) (hp : S.Progress F) (hβ : β ≠ 0) (hs : S.Signed F β) :
    ∃ z, z ≠ 0 ∧ S.Trapped b z := by
  rcases hβ.lt_or_gt with hn|hn
  · have hi : S.Inward F := by
      intro z hz hx hg
      obtain ⟨L,hL,hpos⟩ := hs z hz hx hg
      exact ⟨L,hL,neg_of_mul_pos_right hpos hn.le⟩
    obtain ⟨z,hz,ht⟩ := S.forward hr hf hc hp hi
    exact ⟨z,fun h => S.pos.ne (by simpa [h] using hz.2),ht⟩
  · have hi : S.Inward (-F) := by
      intro z hz hx hg
      obtain ⟨L,hL,hpos⟩ := hs z hz hx hg
      refine ⟨L,hL,?_⟩
      rw [Pi.neg_apply,map_neg]
      exact neg_neg_of_pos (pos_of_mul_pos_right hpos hn.le)
    obtain ⟨z,_,hz⟩ := S.starts 1 one_pos
    exact ⟨z,S.nonzero hz,S.backward hr hb hp hi hz⟩

theorem negative_arc (hr : Reverses f b) (hf : Euler.Traces f F) (hb : Euler.Traces b (-F))
    (hc : Continuous F) (hp : S.Progress F) (hβ : β ≠ 0) (hs : S.Signed F β) :
    ∃ γ : ℝ → E, Tendsto γ atBot (𝓝 0) ∧
      ∀ t, t ≤ 0 → HasDerivAt γ (F (γ t)) t ∧ γ t ∈ S.K ∧ 0 < S.X (γ t) := by
  obtain ⟨z,hz,ht⟩ := S.trap hr hf hb hc hp hβ hs
  refine ⟨fun t => b.run z (-t),(S.converges hr hb hc hp hz ht).comp tendsto_neg_atBot_atTop,?_⟩
  intro t ht'
  have hn := neg_nonneg.mpr ht'
  obtain ⟨hl,hk⟩ := ht _ hn
  refine ⟨?_,hk,S.positive hk (hr.symm.nonzero hz hn hl)⟩
  simpa [Function.comp_def] using (hb z _ hn hl).scomp t (hasDerivAt_neg t)

variable [FiniteDimensional ℝ E] [HasContDiffBump E] [CompleteSpace E]

theorem departure (hf : LocallyLipschitz F) (hz : F 0 = 0) (hp : S.Progress F)
    (hβ : β ≠ 0) (hs : S.Signed F β) :
    ∃ γ : ℝ → E, Tendsto γ atBot (𝓝 0) ∧
      ∀ t, t ≤ 0 → HasDerivAt γ (F (γ t)) t ∧ γ t ∈ S.K ∧ 0 < S.X (γ t) :=
  S.negative_arc (reverses_lip hf hz) (fun _ _ _ hl => solves_lip hf hl)
    (fun _ _ _ hl => solves_lip hf.neg hl) hf.continuous hp hβ hs

end Plane.Departure.Strip
