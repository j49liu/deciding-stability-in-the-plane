import Plane.ArmDepth
import Plane.BranchQueryDefs

/-!
# Polynomial constraints along the zero set of a chain

The undivided generators retain the original values on every chart.
The divided pair locates the candidate branches. At a free endpoint
the constraints need only be tested on the marked graph.
-/
noncomputable section
namespace Plane.Chain
open Euler.Net Filter Topology

def Query.shift (Q : Query) : Query :=
  Q.map (fun C => C.map (fun p => (upTwo p.1,p.2)))

theorem Query.shift_pr : Primrec Query.shift := by
  have h : Primrec (fun C : List (Poly × Bool) => C.map (fun p => (upTwo p.1,p.2))) :=
    Primrec.list_map (g := fun _ (p : Poly × Bool) => (upTwo p.1,p.2)) .id
      ((upTwo_pr.comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)).to₂
  exact Primrec.list_map (g := fun _ (C : List (Poly × Bool)) =>
    C.map (fun p => (upTwo p.1,p.2))) .id (h.comp .snd).to₂

def Query.test (Q : Query) (v : ℕ → Pt → ℝ) (z : Pt) :=
  Holds (fun i => v i z) Q

theorem Query.test_shift (Q : Query) (v : ℕ → Pt → ℝ) (s : Bool) (r : ℕ) :
    Q.shift.test (pullGenerators v s r) =
      Q.test v ∘ BlowupJet.chart s (Focal.Exact.algebraicNames.val r) := by
  funext z
  apply propext
  constructor
  · rintro ⟨C,hC,h⟩
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hC
    refine ⟨B,hB,?_⟩
    simp only [List.forall_mem_map,upTwo_value] at h
    exact h
  rintro ⟨C,hC,h⟩
  refine ⟨_,List.mem_map_of_mem hC,?_⟩
  simp only [List.forall_mem_map,upTwo_value]
  exact h

def Query.accumulates (Q : Query) (v : ℕ → Pt → ℝ) (F : Pt → Pt) :=
  ∃ᶠ z in 𝓝[≠] (0:Pt), F z = 0 ∧ Q.test v z

end Plane.Chain

namespace Plane.Resolve.Arm.Ask
open Euler.Net Chain AlgebraicSeries BlowupJet Filter Topology
open Focal.Exact (algebraicNames)

variable {p : Node} {A : Jet} {F G : GermMap} {v : ℕ → Pt → ℝ} {m : ℕ}
  {a : Option Bool} {s b : Bool} {r : ℕ} {c : ℝ} {P : Pt → Prop}

structure State (p : Node) (A : Jet) (F : GermMap) (v : ℕ → Pt → ℝ) : Prop where
  coef : Coefficients machine p.1 A
  exp : Expansion A F
  system : Chain.System p.2.1 v
  raw : ∃ N : GermMap, (∀ᶠ z in 𝓝 (0:Pt), ∀ k,
    N z k = value (fun i => v i z) (field p.2.1 k)) ∧ Exceptional p.2.2 N F

theorem State.down (h : State p A F v) (ho : Order A m)
    (hb : Route.Good (s,b,r)) (hg : Expansion (child A m s (algebraicNames.val r)) G)
    (ht : ∀ᶠ z in 𝓝 (0:Pt), F (chart s (algebraicNames.val r) z) = z 0 ^ m • G z) :
    State (descend p s r b) (child A m s (algebraicNames.val r)) G (pullGenerators v s r) := by
  obtain ⟨N,hN,hx⟩ := h.raw
  refine ⟨program_step h.coef ho s r,hg,h.system.pull s r,
    N ∘ chart s (algebraicNames.val r),?_,?_⟩
  · filter_upwards [(chart_tendsto s (algebraicNames.val r)).eventually hN] with z hz k
    change N _ k = value _ (field (Chain.pull p.2.1 s r) k)
    rw [hz,pull_field,upTwo_value]
    rfl
  change Exceptional (Route.change (s,b,r) p.2.2) _ _
  rw [hb.inc]
  exact hx.step hb.rule ht

def Miss (a : Option Bool) (F : GermMap) (P : Pt → Prop) :=
  ∀ᶠ z in 𝓝 (0:Pt), Off a z → F z = 0 → ¬ P z

theorem miss_root (Q : Query) : ¬ Miss none F (Q.test v) ↔ Q.accumulates v F := by
  unfold Query.accumulates Filter.Frequently Miss
  rw [eventually_nhdsWithin_iff]
  simp only [Off,Set.mem_compl_iff,Set.mem_singleton_iff,not_and]

theorem miss_clear (hf : Expansion A F) (hn : F 0 ≠ 0) : Miss a F P := by
  filter_upwards [hf.analytic.continuousAt.eventually_ne hn] with z hz _ he
  exact (hz he).elim

theorem miss_graph {ψ : ℝ → ℝ} (hf : Expansion A F) (hm : Mark A F m ψ) :
    ¬ Miss (some false) F P ↔ ∃ᶠ t in 𝓝[≠] (0:ℝ), P ![t,ψ t] := by
  rw [Filter.Frequently,eventually_nhdsWithin_iff]
  apply not_congr
  constructor
  · intro h
    filter_upwards [(graph_near hm.analytic hm.zero).eventually (h.and (hm.graph hf))]
      with x hx hn
    exact hx.1 ⟨hn,by simp⟩ (hx.2.mpr rfl)
  intro h
  filter_upwards [((continuous_apply 0).continuousAt.tendsto (x := (0:Pt))).eventually h,
    hm.graph hf] with z hz hg h₁ h₂
  have he : (![z 0,ψ (z 0)] : Pt) = z := by
    funext k
    fin_cases k
    · rfl
    exact (hg.mp h₂).symm
  exact fun hp => hz h₁.1 (he.symm ▸ hp)

theorem Miss.step (h : Miss a F P) (hc : s = true → c = 0)
    (ht : ∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z) :
    Miss (some (incident a s c)) G (P ∘ chart s c) := by
  filter_upwards [ht,off_chart a hc,(chart_tendsto s c).eventually h] with z he ho hh hu hz
  exact hh (ho.mpr hu) (by rw [he,hz,smul_zero])

theorem miss_of_charts (h : ∀ s c, (s = true → c = 0) → ∃ G : GermMap,
    (∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z) ∧
    Miss (some (incident a s c)) G (P ∘ chart s c)) : Miss a F P := by
  suffices ∀ᶠ z in 𝓝 (0:Pt), z ≠ 0 → Off a z → F z = 0 → ¬ P z by
    filter_upwards [this] with z he ho
    apply he _ ho
    cases a with
    | none => exact ho
    | some _ => exact fun hz => ho.1 (congrFun hz 0)
  apply eventually_charts.mpr
  intro s c hc
  obtain ⟨G,ht,hg⟩ := h s c hc
  filter_upwards [ht,hg,off_chart a hc] with z he hh hu hx ho hz
  rw [he] at hz
  exact hh (hu.mp ho) ((smul_eq_zero.mp hz).resolve_left (pow_ne_zero m hx))

end Plane.Resolve.Arm.Ask
