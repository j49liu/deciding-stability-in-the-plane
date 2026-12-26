import Plane.ReflectResult
import Plane.ReflectChain
import Plane.ReflectPolynomial
import Plane.ReflectPolynomialTable

/-! # Proposition 8.6 on the finite input codes of Theorem 8.1 -/
noncomputable section
namespace Plane
open Focal.Input Filter Topology
open Return.Rotation (reflect)

namespace Chain
def RotationDomain (e : ℕ) := ValidInput e ∧ Linear (represented e)

theorem rotation_admits (e : ℕ) (h : RotationDomain e) :
    Admits graph e (represented e) := by
  have hx := input_represented e h.1
  exact ⟨hx.2,h.2,hx.1.coefficients⟩

theorem center_decisions : Decisions RotationDomain represented := by
  have hv (e : ℕ) (h : RotationDomain e) : ValidInput (reflectCode e) :=
    ⟨_,(input_represented e h.1).reflect⟩
  have he (e : ℕ) (h : RotationDomain e) :
      represented (reflectCode e) =ᶠ[𝓝 0] reflect (represented e) :=
    (input_represented _ (hv e h)).agrees (input_represented _ h.1).reflect
  exact decisions graph_re rotation_admits reflectCode_pr.to_comp (fun e h =>
    ⟨hv e h,reflect_linear (rotation_admits e h) (he e h)⟩) he

theorem Input.center_agrees {e : ℕ} {F : ℂ → ℂ} (h : Input e F) :
    (AlgebraicSeries.Center F ↔ AlgebraicSeries.Center (represented e)) ∧
      (Linear F ↔ Linear (represented e)) := by
  have he := h.agrees (input_represented e ⟨F,h⟩)
  obtain ⟨M⟩ := Sector.model h.analytic h.2
  have hc {G : ℂ → ℂ} (hg : M.F =ᶠ[𝓝 0] G) :
      AlgebraicSeries.Center M.F ↔ AlgebraicSeries.Center G := by
    obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp hg
    exact AlgebraicSeries.center_eq M.lip hr (fun _ hz => hu (by simpa using hz))
  exact ⟨(hc M.eq).symm.trans (hc (M.eq.trans he)),fun hl => hl.congr_of_eventuallyEq he.symm,
    fun hl => hl.congr_of_eventuallyEq he⟩

private theorem reindex {R : Isolates.Graph} (hr : Isolates.Enumerable R)
    {c : ℕ → ℕ} (hc : Computable c) : Isolates.Enumerable (fun e => R (c e)) := by
  have hu : Computable (fun p : ℕ × ℕ × ℕ × Isolates.Coeff => (c p.1,p.2)) :=
    (hc.comp .fst).pair .snd
  have ht {α : Type} [Primcodable α] {p : α → Prop}
      {f : α → α} (hp : REPred p) (hf : Computable f) : REPred (fun a => p (f a)) :=
    Partrec.comp hp hf
  exact ht (p := fun p : ℕ × ℕ × ℕ × Isolates.Coeff => R p.1 p.2.1 p.2.2.1 p.2.2.2) hr hu

theorem Table.Compiled.center_decisions {V : ℕ → ℂ → ℂ} (h : Compiled V) {s : ℕ → ℕ}
    (hs : Computable s) (he : ∀ e, V (s e) = reflect (V e)) :
    Decisions (fun e => Linear (V e)) V := by
  obtain ⟨c,hc,_,hh⟩ := h
  let g : Isolates.Graph := fun e => graph (c e)
  have hg : Isolates.Enumerable g := reindex graph_re hc
  have ha (e : ℕ) (hl : Linear (V e)) : Admits g e (V e) := by
    obtain ⟨A,hA,hx⟩ := (hh e).1.coefficients
    exact ⟨(hh e).2,hl,A,⟨hA.get,hA.exactCoeff⟩,hx⟩
  exact decisions hg ha hs (fun e hl => reflect_linear (ha e hl) (EventuallyEq.of_eq (he e)))
    (fun e _ => EventuallyEq.of_eq (he e))

end Chain

namespace Evolution.PolynomialChart.Rational

theorem center_decisions : Decisions (fun e => Linear (polynomial e)) polynomial :=
  Chain.Table.Compiled.center_decisions polynomial_chain reflectCode_pr.to_comp polynomial_reflectCode

end Evolution.PolynomialChart.Rational

namespace AlgebraicSeries

theorem table_center_decisions (d : ℕ) : Decisions (fun e => Linear (tableField d e)) (tableField d) :=
  Chain.Table.Compiled.center_decisions (table_chain d) (reflectTable_comp.comp (.const d) .id)
    (tableField_reflect d)

theorem variable_center_decisions :
    Decisions (fun e => Linear (variableTable e)) variableTable :=
  Chain.Table.Compiled.center_decisions variable_compiled variableReflect_comp variableTable_reflect

end AlgebraicSeries
end Plane
