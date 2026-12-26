import Plane.SlitDual
import Plane.SlitDualNeg
import Plane.SlitCompute

/-! # Duality of effective first-return germs

The two computations may choose different radii and orientations.
Both use the positive real ray in the original coordinates. Local
inversion does not require computing the size of the common interval.
-/

namespace Plane.ChooseRay.Names
open Return Return.Predictor Set Probe Euler.Net

variable {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}

theorem sections (h : Names D f b F) :
    ∃ (a : ℕ → ℝ) (P : ℕ → ℝ → ℝ),
      Known (UnitDomain D) (fun i _ => a i) ∧
      Known (fun i (x : Pt) => D i ∧ x 0 ∈ Ioo 0 (a i)) (fun i x => P i (x 0)) ∧
      ∀ i, D i → ∃ S : AnalyticSection (f i) (P i) (a i), S.ray = Slit.pt 1 := by
  obtain ⟨s,a,P,S,_,_,ha⟩ := h.interval
  refine ⟨a,P,S.radius,S.known.2,fun i hi => ?_⟩
  let T := (S.rays i hi).analyticSection (S.field.solves i hi) (ha i hi)
  refine ⟨T.unturn,?_⟩
  funext r
  change mirror (s i) ((S.rays i hi).ray r) = Slit.pt 1 r
  simp [(S.rays i hi).shape,Slit.pt]

theorem inverse (h : Names D f b F) :
    ∃ (a c : ℕ → ℝ) (P Q : ℕ → ℝ → ℝ),
      Known (UnitDomain D) (fun i _ => a i) ∧
      Known (UnitDomain D) (fun i _ => c i) ∧
      Known (fun i (x : Pt) => D i ∧ x 0 ∈ Ioo 0 (a i)) (fun i x => P i (x 0)) ∧
      Known (fun i (x : Pt) => D i ∧ x 0 ∈ Ioo 0 (c i)) (fun i x => Q i (x 0)) ∧
      ∀ i, D i → ∃ (S : AnalyticSection (f i) (P i) (a i))
        (T : AnalyticSection (b i) (Q i) (c i)), S.ray = Slit.pt 1 ∧ T.ray = Slit.pt 1 ∧
        (Near fun r => P i (Q i r) = r) ∧ (Near fun r => Q i (P i r) = r) := by
  obtain ⟨a,P,ha,hP,hS⟩ := h.sections
  obtain ⟨c,Q,hc,hQ,hT⟩ := h.neg.sections
  refine ⟨a,c,P,Q,ha,hc,hP,hQ,fun i hi => ?_⟩
  obtain ⟨S,h₁⟩ := hS i hi
  obtain ⟨T,h₂⟩ := hT i hi
  exact ⟨S,T,h₁,h₂,
    S.toSection.first_inverse T.toSection (h.reverse i hi) S.no_earlier T.no_earlier
      (h₁.trans h₂.symm),
    T.toSection.first_inverse S.toSection (h.reverse i hi).symm T.no_earlier S.no_earlier
      (h₂.trans h₁.symm)⟩

/-- Either stability decision reduces to one negated query on the
reversed field. There is no local nonaccumulation assumption. -/
theorem dual (h : Names D f b F) (i : ℕ) (hi : D i) :
    ((f i).LS ↔ ¬ (b i).LAS) ∧ ((f i).LAS ↔ ¬ (b i).LS) := by
  obtain ⟨a,c,P,Q,_,_,_,_,H⟩ := h.inverse
  obtain ⟨S,T,_,_,hp,hq⟩ := H i hi
  exact ⟨S.toSection.dual T.toSection hp,
    not_iff_not.mp (by simpa using (T.toSection.dual S.toSection hq).symm)⟩

end Plane.ChooseRay.Names
