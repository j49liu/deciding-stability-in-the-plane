import Plane.IncomingDirection
import Plane.CycleStability

/-!
# Stability in the presence of an incoming orbit

An incoming orbit precludes stability of the reverse flow. Thus
arbitrarily small cycles are excluded by the winding trap applied
in reverse time. Failure of stability now produces an outgoing
orbit, which has a limiting direction by the paired-tail theorem.
The incoming orbit need not be assumed to have a limiting direction.
-/

namespace Plane.Transverse.Incoming
open Plane.Evolution Plane.LocalFlow Set

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {x : ℂ}

theorem reverse_small (hr : f.Reverses b) (hp : f.SmallCycles) : b.SmallCycles := by
  intro ε hε
  obtain ⟨z,hz,hp,hb⟩ := hp ε hε
  refine ⟨z,hz,(hr.returns_iff _).mp hp,?_⟩
  intro t ht
  obtain ⟨T,hT,h⟩ := hp.repeat
  obtain ⟨n,hn⟩ := exists_nat_gt (t/T)
  have hle := ((div_lt_iff₀ hT).mp hn).le
  have he := hr.backward_from (h n).1 (show t ∈ Icc 0 (n*T) from ⟨ht,hle⟩)
  rw [(h n).2] at he
  rw [he]
  exact hb _ (sub_nonneg.mpr hle)

theorem no_small (hr : f.Reverses b) (hg : b.Solves (-F)) (hc : Continuous F)
    (hi : Cycle.Isolated F) (hx : x ≠ 0) (hf : f.Attracted x) : ¬ b.SmallCycles := by
  obtain ⟨R,hR,hz⟩ := hi
  intro hp
  exact hr.symm.unstable_of_backward_attraction hx hf
    (Winding.trapping hr.symm hg hc.neg hR
      (fun z hn h => neg_ne_zero.mpr (hz z hn h)) hp)

theorem stability (hr : f.Reverses b) (hd : f.Solves F) (hg : b.Solves (-F))
    (hc : Continuous F) (hi : Cycle.Isolated F) (ha : AnalyticAt ℝ F 0)
    (hx : x ≠ 0) (hf : f.Attracted x) :
    (f.LS ↔ f.LAS) ∧
      (f.LAS ↔ ∀ y, y ≠ 0 → b.Attracted y → ¬ b.HasDirection y) := by
  have hn := no_small hr hg hc hi hx hf
  have he := (Cycle.acyclic_local hc hd hr hi (fun h => hn (reverse_small hr h))).1
  refine ⟨he,fun h y hy hb _ => hr.unstable_of_backward_attraction hy hb h.1,?_⟩
  intro h
  apply he.mp
  by_contra hu
  obtain ⟨R,hR,hz⟩ := hi
  unfold SmallCycles at hn
  push Not at hn
  obtain ⟨ε,hε,hε'⟩ := hn
  obtain ⟨r,hp,hr'⟩ := exists_between (lt_min hR hε)
  obtain ⟨hrR,hrε⟩ := lt_min_iff.mp hr'
  have hnz (z : ℂ) (hn : z ≠ 0) (hle : ‖z‖ ≤ r) : (-F) z ≠ 0 :=
    neg_ne_zero.mpr (hz z hn (hle.trans_lt hrR))
  have hnc (z : ℂ) (hn : z ≠ 0) (ht : b.Trapped z r) : ¬ b.Returns z := by
    intro hp'
    obtain ⟨t,ht',he⟩ := hε' z hn hp'
    exact (ht t ht').2.not_gt (hrε.trans_le he)
  obtain ⟨y,hy,_,hb⟩ := first_backward hc.neg hg hr hu hp hnz hnc
  exact h y hy hb (outgoing hr hd hg ha hx hy hf hb)

/-- The characteristic-trajectory criterion for the original field.
Analyticity is required at zero, and other equilibria outside the disk are allowed.
Neither time direction requires forward completeness. -/
theorem criterion (hl : LocallyLipschitz F) (hz : F 0 = 0)
    (hi : Cycle.Isolated F) (ha : AnalyticAt ℝ F 0)
    (hx : x ≠ 0) (hf : (evolution_lip hl hz).Attracted x) :
    let b := evolution_lip (F := -F) hl.neg (by simp [hz])
    (ODE.LS F ↔ ODE.LAS F) ∧
      (ODE.LAS F ↔ ∀ y, y ≠ 0 → b.Attracted y → ¬ b.HasDirection y) := by
  dsimp only
  rw [← (realizes_lip hl hz).ls,← (realizes_lip hl hz).las]
  exact stability (reverses_lip hl hz) (evolution_solves_lip hl hz)
    (evolution_solves_lip hl.neg _) hl.continuous hi ha hx hf

end Plane.Transverse.Incoming
