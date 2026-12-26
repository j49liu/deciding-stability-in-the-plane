import Plane.MarkTrace
import Plane.MarkTest
import Plane.MarkRouteRE
import Plane.GermIsolation

/-!
# Deciding isolation for finite Noetherian data

One search certifies isolation by a finite jet. The other either proves
that both entries vanish identically or finds a path to a simple graph
on which both vanish.
-/
noncomputable section
namespace Plane.Chain
open Euler Euler.Net AlgebraicSeries Filter Topology Search Foliate
open Resolve (Expansion)
open Resolve.Route (Reach)

def Accumulation (e : ℕ) :=
  (Witness e (field e 0) ∧ Witness e (field e 1)) ∨ Reach Tip e

theorem accumulation_re : REPred Accumulation := by
  have yes (k : Fin 2) := Euler.pre (witness_re equal_re) (Primrec.id.pair (field_pr .id k))
  exact either (both (yes 0) (yes 1)) (Resolve.Route.reach_re tip_re)

variable {e : ℕ} {F : Pt → Pt}

private theorem represents_zero (h : Represents e F) :
    (Witness e (field e 0) ∧ Witness e (field e 1)) ↔ F =ᶠ[𝓝 0] 0 := by
  obtain ⟨v,hv,hh⟩ := h
  rw [witness_iff hv,witness_iff hv]
  unfold Vanishes
  constructor
  · rintro ⟨h₀,h₁⟩
    filter_upwards [hh,h₀,h₁] with z hf hz₀ hz₁
    funext k
    exact (hf k).trans (by fin_cases k; exact hz₀; exact hz₁)
  intro ha
  exact ⟨(ha.and hh).mono fun z hd => (hd.2 0).symm.trans (congrFun hd.1 0),
    (ha.and hh).mono fun z hd => (hd.2 1).symm.trans (congrFun hd.1 1)⟩

private theorem reach_iff (h : Represents e F) : Reach Tip e ↔ Resolve.Route.Found F none := by
  unfold Reach Resolve.Route.Found
  simp_rw [fun l => (Resolve.Route.represents h l).tip]

private theorem zero_expansion : Expansion 0 F ↔ F =ᶠ[𝓝 0] 0 := by
  have hh (z : Pt) : term 0 z = 0 := by funext i; simp [term]
  constructor
  · intro h
    filter_upwards [h] with z hz
    rw [hh] at hz
    exact hz.unique hasSum_zero
  intro h
  filter_upwards [h] with z hz
  rw [hh,hz]
  exact hasSum_zero

theorem Represents.accumulation (h : Represents e F) (hz : F 0 = 0) :
    Accumulation e ↔ ¬ Isolates.Isolated F := by
  rw [Accumulation,represents_zero h,reach_iff h,← zero_expansion]
  constructor
  · rintro (ht|ht) hi
    · exact ht.nonzero hi rfl
    exact ht.detects ((Resolve.avoids_root hz).mpr hi)
  intro hn
  obtain ⟨A,hc,hA⟩ := h.coefficients
  by_cases ha : A = 0
  · exact .inl (ha ▸ hA)
  exact .inr ((Resolve.found_iff hA hz ha ((BlowupJet.recode graph_re).mpr hc)).mpr hn)

/-- Isolation in Theorem 7.1. The input consists of the finite chain
and its two output expressions. -/
theorem isolation {D : ℕ → Prop} {V : ℕ → ℂ → ℂ} (h : ∀ e, D e → Input e (V e)) :
    DecidesOn D (fun e => Cycle.Isolated (V e)) := by
  obtain ⟨B,hB,hb⟩ := Guess.isolation graph_re (compile h)
  apply race hB accumulation_re
  intro e he
  refine ⟨hb e he,?_⟩
  rw [(h e he).1.accumulation (by simp [pointField,(h e he).2]),isolated_pointField]
  simp [(h e he).2]

end Plane.Chain
