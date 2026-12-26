import Plane.Monodromy
import Plane.SlitRadius
import Plane.SlitResult

/-! # A computable interval of analytic first returns -/
noncomputable section
namespace Plane.Slit
open Euler Euler.Net Probe Scalar Numeric Monodromy Set Return Return.Predictor Filter Topology

variable {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F H : ℕ → ℂ → ℂ}
    {v : ℕ → ℂ} {R : ℕ → ℝ}

/-- The search needs no modulus for shrinking or positive lower bound for
the return time. These are conclusions of the geometric argument. -/
theorem Disks.interval (s : Disks D f b F H v R)
    (hl : ∀ i, D i → LocallyLipschitz (F i)) (hz : ∀ i, D i → F i 0 = 0)
    (ha : ∀ i, D i → ∀ z, ‖z‖ < R i → AnalyticAt ℝ (F i) z) :
    ∃ (a : ℕ → ℝ) (P : ℕ → ℝ → ℝ) (h : Slit.Input D f F v a P),
      RegularArcs h ∧ (∀ i (hi : D i), AnalyticOnNhd ℝ (h.rays i hi).time (Ioo 0 (a i))) ∧
      ∀ i, D i → AnalyticOnNhd ℝ (P i) (Ioo 0 (a i)) := by
  obtain ⟨a,hk,hh⟩ := s.radius
  have hx i (hi : D i) := Monodromy.extend (s.forward i hi) (s.backward i hi)
    (hl i hi) (hz i hi) (ha i hi) (s.orientation i hi) (hh i hi)
  choose! P h using hx
  choose t ht using h
  refine ⟨a,P,⟨s.field,s.unit,hk,t⟩,?_,fun i hi => (ht i hi).1,fun i hi => (ht i hi).2.1⟩
  intro i hi r hr u hu
  exact ha i hi _ ((ht i hi).2.2 r hr u hu)

theorem Disks.procedure (s : Disks D f b F H v R)
    (hl : ∀ i, D i → LocallyLipschitz (F i)) (hz : ∀ i, D i → F i 0 = 0)
    (ha : ∀ i, D i → ∀ z, ‖z‖ < R i → AnalyticAt ℝ (F i) z) :
    (∃ A, REPred A ∧ ∀ i, D i → (A i ↔ ¬ ((f i).LS ∧ Rotation.Center (f i)))) ∧
    ((∀ i, D i → NoSmallIsolated (f i)) →
      ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ i, D i →
        ∀ᶠ n in atTop, Correct (f i).LS (f i).LAS (G i n)) := by
  obtain ⟨a,P,h,hh,_,_⟩ := s.interval hl hz ha
  have hr (i : ℕ) (hi : D i) := (s.forward i hi).reverse
  exact ⟨h.center hh hr,h.analytic_predictions hh hr⟩

end Plane.Slit
