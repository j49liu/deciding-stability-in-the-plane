import Plane.ShearOrder
import Plane.ShearSearchDefs
import Plane.ShearTangency

/-! # Recognizing the graph and the tangency flag -/
noncomputable section
namespace Plane.Foliate.Route
open Euler Euler.Net Chain Branch Filter Topology AlgebraicSeries
open Resolve (GermMap Expansion Jet)
open BlowupJet (machine machine_re query query_re query_nonzero Nonzero nonzero_re)

def markTest (d : Data) (Q : Poly) (a m : ℕ) :=
  0 < m ∧ query machine Nonzero d.1 0 m ∧ MarkCheck d.2.1 Q a m

def tangentTest (e : ℕ) (Q : Poly) (a : ℕ) (p : Pair) (k : ℕ) (y : Bool) :=
  let T := tangencyNumerator e Q p.1 p.2 k
  if y then Accept e Q T a (tangent e Q) else Reject e Q T a

section
variable {α : Type} [Primcodable α] {e a k m : α → ℕ} {Q : α → Poly} {p : α → Pair}
  {d : α → Data}

theorem markTest_re (hd : Primrec d) (hQ : Primrec Q) (ha : Primrec a) (hm : Primrec m) :
    REPred (fun z => markTest (d z) (Q z) (a z) (m z)) :=
  both (Primrec.nat_lt.comp (.const 0) hm).computablePred.to_re
    (both (query_re machine_re nonzero_re (Primrec.fst.comp hd) (.const 0) hm)
      (markCheck_re (Primrec.fst.comp (Primrec.snd.comp hd)) hQ ha hm))

theorem tangentTest_re (he : Primrec e) (hQ : Primrec Q) (ha : Primrec a)
    (hp : Primrec p) (hk : Primrec k) (y : Bool) :
    REPred (fun z => tangentTest (e z) (Q z) (a z) (p z) (k z) y) := by
  have ht := tangencyNumerator_pr he hQ (Primrec.fst.comp hp) (Primrec.snd.comp hp) hk
  cases y
  · exact reject_re he hQ ht ha
  exact accept_re he hQ ht ha (tangent_pr he hQ)
end

variable {F G H : GermMap} {A B C : Jet} {e a m k : ℕ} {Q : Poly} {p : Pair}
  {v : ℕ → Pt → ℝ} {P : Pt → ℝ} {ψ : ℝ → ℝ} {d : Data}

theorem tangentTest_iff (h : Chart e Q a v P ψ)
    (hx : Resolve.Exceptional (some false) (pair p v) F) (hf : Expansion A F)
    (hg : Expansion C G) (he : ∀ᶠ z in 𝓝 (0:Pt), sheared F ψ z = z 1 ^ k • G z)
    (y : Bool) : tangentTest e Q a p k y ↔ (y = true ↔ Inv C true) := by
  rw [(flags h hx hf hg he).2]
  cases y
  · simp only [tangentTest,Bool.false_eq_true,ite_false,false_iff,h.reject,Ne,
      jet_zero (restrict_analytic h.system h.curve h.origin _)]
    rfl
  simp only [tangentTest,ite_true,true_iff,h.accept,
    jet_zero (restrict_analytic h.system h.curve h.origin _)]
  rfl

theorem Synced.markTest (h : Synced d (some false) v B H A F)
    (hh : markTest d Q a m) :
    ∃ P ψ, Chart d.2.1 Q a v P ψ ∧ Resolve.Mark B H m ψ := by
  obtain ⟨hm,hr,hw,ht,hb⟩ := hh
  obtain ⟨P,hP,hf⟩ := (h.base.system.rows_iff _ a).mp hw
  obtain ⟨ψ,hc⟩ := ht.chart h.base.system hP hf
  obtain ⟨N,hN,hx⟩ := h.base.raw
  refine ⟨P,ψ,hc,hm,(query_nonzero h.base.coef _ _).mp hr,hc.curve,hc.origin,?_⟩
  exact (hx.vanish_iff h.base.exp hc.curve hc.origin m).mp ((common_along hc hN m).mp hb)


theorem Synced.name (h : Synced d (some false) v B H A F)
    (hm : Resolve.Mark B H m ψ) :
    ∃ Q a P, Route.markTest d Q a m ∧ Chart d.2.1 Q a v P ψ := by
  obtain ⟨N,hN,hx⟩ := h.base.raw
  have hv : System d.2.1 v := h.base.system
  obtain ⟨a,j,i,P,hP,hf,hd,hs⟩ := hm.named h.base.exp hx
  let Q := (dy d.2.1)^[j] (field d.2.1 i)
  have he : ∀ᶠ z in 𝓝 (0:Pt), Chain.eval v Q z = z 0 ^ a * P z := by
    filter_upwards [hv.field_dy hN j i,hf] with z hz hh using hz.symm.trans hh
  have hc : Chart d.2.1 Q a v P ψ := ⟨hv,hP,he,hd,hm.analytic,hm.zero,hs⟩
  have hz : P 0 = 0 := by rw [← graph_origin hc]; exact hs.self_of_nhds
  refine ⟨Q,a,P,⟨hm.pos,(query_nonzero h.base.coef _ _).mpr hm.regular,
    (hv.rows_iff _ a).mpr ⟨P,hP,he⟩,(transverse_iff hv hP he).mpr ⟨hz,hd⟩,?_⟩,hc⟩
  exact (common_along hc hN m).mpr
    ((hx.vanish_iff h.base.exp hm.analytic hm.zero m).mpr hm.vanish)

end Plane.Foliate.Route
