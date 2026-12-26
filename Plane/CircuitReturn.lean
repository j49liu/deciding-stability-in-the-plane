import Plane.CircuitDeparture
import Plane.CircuitSection
import Plane.GermClassification

/-! # The return germ of a monodromic analytic equilibrium

Take the label of each point in the slit plane to be the radius of
its first hit. An outgoing section measures the return, and an incoming
section measures the identity. Passing around the circle equates their
tags. A tag may record the existence of a word of coded transitions.
-/
noncomputable section
namespace Plane.Foliate.Circuit
open AlgebraicSeries Filter Topology Set BlowupJet Evolution Return Return.Predictor LocalFlow

variable {V : ℂ → ℂ} {f b : Evolution ℂ} {α : Type*} {C : Labels α}

theorem Oriented.section (ho : Oriented V) (hz : V 0 = 0) (hl : LocallyLipschitz V)
    (ha : AnalyticAt ℝ V 0) (hm : Monodromic V) (hr : f.Reverses b)
    (hd : f.Solves V) (hb : b.Solves (-V)) :
    ∃ (P : ℝ → ℝ) (a : ℝ) (s : AnalyticSection f P a), ContinuousOn s.time (Ioo 0 a) ∧
      ∀ {C : Labels α}, Admissible C → CornerLaw C → C.tag P = C.tag id := by
  obtain ⟨c,m,A,F,h⟩ := ho
  obtain ⟨v,hv⟩ := direction c
  obtain ⟨P,a,s,ht,hs⟩ := section_exists hz hl ha hm hr hd hb hv.unit (h.speed hv)
  have hi : ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → V z ≠ 0 := by
    obtain ⟨d,hd',hh⟩ := hm.1
    filter_upwards [Metric.ball_mem_nhds 0 hd'] with z h' hn
    exact hh _ hn (by simpa using h')
  have ht' := label_tracks hd ha hi hv.unit
  refine ⟨P,a,s,ht,?_⟩
  intro C hc cor
  rw [← hc.congr hs]
  let p : Bool → α := fun j => C.tag (sideLabel f v (sign j))
  have hq : p false = p true := by
    apply lap hc cor ha hz hm hv ht' p
    intro j
    filter_upwards [self_mem_nhdsWithin,(pos_scale (sign_ne j)).eventually
      (h.side hd hl hv hc)] with t ht hu
    rw [hu]
    change 0 < t at ht
    cases j <;> simp [p,sideLabel,sign,ht,ht.not_gt,one_pos.not_gt]
  simpa [p,sideLabel,sign,one_pos.not_gt] using hq

/-- The one-dimensional endpoint operations and the finiteness theorem
are supplied by the second build. -/
def PassageLaw (C : (ℝ → ℝ) → Labels Prop) :=
  ∀ P, Admissible (C P) ∧ CornerLaw (C P) ∧ (C P).tag P ∧
    ∀ {f : Evolution ℂ} {a : ℝ} (s : AnalyticSection f P a),
      ContinuousOn s.time (Ioo 0 a) → (C P).tag id → NoSmallIsolated f

variable {T : (ℝ → ℝ) → Labels Prop}

theorem PassageLaw.oriented (h : PassageLaw T) (ho : Oriented V)
    (hz : V 0 = 0) (hl : LocallyLipschitz V) (ha : AnalyticAt ℝ V 0) (hm : Monodromic V)
    (hr : f.Reverses b) (hd : f.Solves V) (hb : b.Solves (-V)) : NoSmallIsolated f := by
  obtain ⟨P,a,s,ht,hp⟩ := ho.section (α := Prop) hz hl ha hm hr hd hb
  obtain ⟨hc,hk,he,hs⟩ := h P
  exact hs s ht ((hp hc hk).mp he)

theorem PassageLaw.nonaccumulation (h : PassageLaw T) : Nonaccumulation := by
  intro X hl hz ha hm
  have hr := reverses_lip hl hz
  have hd := evolution_solves_lip hl hz
  have hb := evolution_solves_lip hl.neg (show (-X) 0 = 0 by simp [hz])
  rcases orientable ha hz hm with ho|ho
  · exact h.oriented ho hz hl ha hm hr hd hb
  apply noSmall_reverse hr
  have hm' : Monodromic (-X) := ⟨hm.1.neg,hm.2.2,by simpa using hm.2.1⟩
  exact h.oriented ho (by simp [hz]) hl.neg ha.neg hm' hr.symm hb (by simpa using hd)

end Plane.Foliate.Circuit
