import Plane.LocalQueryGerm

/-! # Local stability queries on finite Noetherian codes -/
noncomputable section
namespace Plane.Chain
open Euler.Net Filter Topology

def ValidInput (e : ℕ) := ∃ F, Input e F

open Classical in
/-- A semantic representative only. The algorithm reads the code alone. -/
def represented (e : ℕ) : ℂ → ℂ := if h : ValidInput e then h.choose else 0

theorem input_represented (e : ℕ) (he : ValidInput e) : Input e (represented e) := by
  rw [represented, dite_eq_left he]
  exact he.choose_spec

theorem Input.agrees {e : ℕ} {F G : ℂ → ℂ} (h : Input e F) (h' : Input e G) :
    F =ᶠ[𝓝 0] G := by
  obtain ⟨A,hA⟩ := h.1.compile (by simp [pointField,h.2])
  obtain ⟨B,hB⟩ := h'.1.compile (by simp [pointField,h'.2])
  have he : A = B := by
    funext p
    obtain ⟨i,j⟩ := p
    obtain ⟨a,ha⟩ := hA.get i j
    exact (hA.exactCoeff _ _ _ ha).symm.trans (hB.exactCoeff _ _ _ ha)
  subst B
  exact hA.agrees.symm.trans hB.agrees

theorem Input.represented_iff {e : ℕ} {F : ℂ → ℂ} (h : Input e F) :
    (ODE.LS F ↔ ODE.LS (represented e)) ∧ (ODE.LAS F ↔ ODE.LAS (represented e)) :=
  LocalQuery.congr h.analytic h.2 (h.agrees (input_represented e ⟨F,h⟩))

theorem local_queries : LocalQuery.Both ValidInput represented reverseCode := by
  have hv (e : ℕ) (he : ValidInput e) : ValidInput (reverseCode e) :=
    ⟨_,(input_represented e he).reverse⟩
  apply LocalQuery.Both.of_reverse reverseCode_pr.to_comp hv
  · exact fun e he => (input_represented _ (hv e he)).agrees (input_represented e he).reverse
  · exact fun e he => (input_represented e he).analytic
  · exact fun e he => (input_represented e he).2
  · exact monodromy input_represented
  exact stability_off_monodromy (fun e he => input_represented e he.1) (fun _ he => he.2)

end Plane.Chain
