import Plane.AdaptPlanRE

/-!
# Computing finite adapted blow-up certificates from Taylor programs

Every split contains the order of exceptional division, the invariance
flag, the algebraic exceptional labels and a sample grid. The two axial
directions are always checked. The validity predicate requires the
actual child program indices and checks the incident branches.
-/
noncomputable section
namespace Plane.Foliate.Adapt
open Euler Euler.Net AlgebraicSeries BlowupJet
open Resolve (Expansion)

theorem resolution {g : Isolates.Graph} (hg : Isolates.Enumerable g) :
    ∃ (Z : Eigen.Input → Prop) (Y : ℕ → Part Certificate),
      REPred Z ∧ Correct Z Adapted ∧ Partrec Y ∧
      ∀ {e A F}, Coefficients g e A → Expansion A F → Alone F →
        ∃ c ∈ Y e, Certificate.Valid Z (compile hg e) c ∧
          ∃ (m : Bool → ℝ → ℕ) (G : Bool → ℝ → Pt → Pt),
            (∀ s a, Step A F s a (m s a) (G s a)) ∧
            ∀ s a, (s = true → a = 0) →
              AdaptLevel c.1 (child A s a (m s a)) (G s a) false := by
  obtain ⟨Z,_,hz,_,ht⟩ := adapted_decision machine_re
  have hZ : Correct Z Adapted := fun he b x y hx hy => (ht he b x y hx hy).1
  obtain ⟨Y,hY,hy⟩ := select (P := Certificate.Valid Z) (certificate_re hz)
  refine ⟨Z,_,hz,hZ,hY.comp (compile_pr hg).to_comp,?_⟩
  intro e A F he hf ha
  have hr (n : ℕ) := (adapt_root_correct (adapt_iterate_correct hZ n)
    ((recode hg).mpr he)).trans (adapt_root_iff hf ha)
  obtain ⟨m,G,n,hs,hl⟩ := adapt_resolve hf ha
  obtain ⟨c,hc,hv⟩ := hy (compile hg e)
    (certificate_exists ((hr n).mpr ⟨m,G,hs,hl⟩))
  exact ⟨c,hc,hv,(hr c.1).mp (Certificate.sound (c := c) hv)⟩

end Plane.Foliate.Adapt
