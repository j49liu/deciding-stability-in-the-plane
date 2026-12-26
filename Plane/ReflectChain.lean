import Plane.ShearRawStep
import Plane.ChainCompiler
import Plane.RotationDefs

/-!
# Reflected time reversal for finite Noetherian chains

Composing each generator with conjugation negates its partial
derivative in the imaginary direction. Conjugation and time reversal
together negate the real component of the output. Two terms cancel
each other and record the original index, even on codes outside the promise.
-/

noncomputable section
namespace Plane.Chain
open Euler.Net Filter Topology
open Escape (coords)
open Foliate.Route (literal minusName literal_eval literal_pr)
open scoped ComplexConjugate

private def mirror : Pt →L[ℝ] Pt :=
  coords.toContinuousLinearMap.comp
    (Complex.conjCLE.toContinuousLinearMap.comp coords.symm.toContinuousLinearMap)

private theorem mirror_eq (z : Pt) : mirror z = coords (conj (coords.symm z)) := rfl
private theorem mirror_fst (z : Pt) : mirror z 0 = z 0 := rfl
private theorem mirror_snd (z : Pt) : mirror z 1 = -z 1 := rfl

private theorem mirror_tendsto : Tendsto mirror (𝓝 0) (𝓝 0) := by
  simpa using (mirror.continuous.continuousAt (x := 0)).tendsto

private def mirrorRow (e : ℕ) (r : Row) : Row :=
  (r.1,r.2.1,times (literal e minusName) r.2.2)

private def outX (e : ℕ) : Poly :=
  [[e]] ++ times (literal e minusName) ([[e]] ++ field e 0)

def reflectCode (e : ℕ) :=
  Encodable.encode ((get e).1.map (mirrorRow e),outX e,field e 1)

theorem reflectCode_pr : Primrec reflectCode := by
  have hr : Primrec₂ mirrorRow := by
    have hp := Primrec.snd (α := ℕ) (β := Row)
    have hy := times_pr.comp (literal_pr.comp .fst (.const minusName))
      (Primrec.snd.comp (Primrec.snd.comp hp))
    exact ((Primrec.fst.comp hp).pair ((Primrec.fst.comp (Primrec.snd.comp hp)).pair hy)).to₂
  have hu := Primrec.list_map (g := mirrorRow) (Primrec.fst.comp get_pr) hr
  have ht : Primrec (fun e : ℕ => [[e]]) :=
    Primrec.list_cons.comp (Primrec.list_cons.comp .id (.const [])) (.const [])
  have hx : Primrec outX := Primrec.list_append.comp ht (times_pr.comp
    (literal_pr.comp .id (.const minusName)) (Primrec.list_append.comp ht (field_pr .id 0)))
  exact Primrec.encode.comp (hu.pair (hx.pair (field_pr .id 1)))

private theorem reflect_get (e : ℕ) :
    get (reflectCode e) = ((get e).1.map (mirrorRow e),outX e,field e 1) := by
  simp [get,reflectCode]

theorem reflect_injective : Function.Injective reflectCode := by
  intro a b he
  have hh := congrArg (fun n => (get n).2.1) he
  simp only [reflect_get,outX,List.singleton_append,List.cons.injEq] at hh
  exact hh.1.1

private theorem mirror_row (e i : ℕ) : row (reflectCode e) i = mirrorRow e (row e i) := by
  simp only [row,reflect_get,List.length_map]
  have hd (k : ℕ) : mirrorRow e (k,[],[]) = (k,[],[]) := by rfl
  rw [← hd (i - (get e).1.length),List.getD_map,hd]

variable {e : ℕ} {v : ℕ → Pt → ℝ}

private theorem mirror_minus (h : System e v) :
    ∀ᶠ z in 𝓝 (0:Pt), value (fun i => v i (mirror z)) (literal e minusName) = -1 := by
  have hm : Isolates.Level.read minusName = -1 := by
    simpa [minusName,Isolates.Level.read] using (Focal.Exact.algebraicNames.rat (-1)).choose_spec
  exact (mirror_tendsto.eventually (literal_eval h minusName)).mono fun _ hz => hz.trans hm

private theorem mirror_system (h : System e v) :
    System (reflectCode e) (fun i => v i ∘ mirror) := by
  refine ⟨fun i => (h.analytic i).comp_of_eq (mirror.analyticAt _) (map_zero _),
    fun i => ?_,fun i => ?_⟩
  · rw [Function.comp_apply,map_zero,h.init,initial,initial,mirror_row]
    rfl
  filter_upwards [mirror_tendsto.eventually (h.analytic i).eventually_analyticAt,
    mirror_tendsto.eventually (h.equation i),mirror_minus h] with z ha he hn w
  have hd := ha.differentiableAt.hasFDerivAt.comp z mirror.hasFDerivAt
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,he,mirror_fst,mirror_snd,mirror_row]
  simp only [mirrorRow,Function.comp_apply,times_value,hn]
  ring

theorem Input.reflect {F : ℂ → ℂ} (h : Input e F) :
    Input (reflectCode e) (Plane.Return.Rotation.reflect F) := by
  obtain ⟨⟨v,hv,he⟩,hz⟩ := h
  refine ⟨⟨_,mirror_system hv,?_⟩,by simp [Plane.Return.Rotation.reflect,hz]⟩
  filter_upwards [mirror_tendsto.eventually he,mirror_minus hv] with z hx hn k
  have h0 : pointField (Plane.Return.Rotation.reflect F) z 0 = -pointField F (mirror z) 0 := by
    simp [pointField,Plane.Return.Rotation.reflect,mirror_eq]
  have h1 : pointField (Plane.Return.Rotation.reflect F) z 1 = pointField F (mirror z) 1 := by
    simp [pointField,Plane.Return.Rotation.reflect,mirror_eq]
  fin_cases k
  · change pointField _ z 0 = value (fun i => v i (mirror z)) (field (reflectCode e) 0)
    rw [h0,hx,show field (reflectCode e) 0 = outX e by simp [field,reflect_get],
      outX,value_append,times_value,value_append,hn]
    ring
  · change pointField _ z 1 = value (fun i => v i (mirror z)) (field (reflectCode e) 1)
    rw [h1,hx,show field (reflectCode e) 1 = field e 1 by simp [field,reflect_get]]

end Plane.Chain
