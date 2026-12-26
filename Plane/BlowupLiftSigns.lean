import Plane.BlowupLiftEndpoint

/-! # Characteristic arcs and signs on the exceptional line -/
noncomputable section
namespace Plane.BlowupLift
open Filter Topology Set Euler.Net AlgebraicSeries Departure
open BlowupJet (orientation sign sign_ne)

variable {F G : ℂ → ℂ} {A : Index → Pt} {p : Chart} {b : Bool} {m : ℕ}

/-- A regular invariant component cannot contain the endpoint of an arc
lying off it. The conclusion holds on both sides. -/
theorem regular_invariant (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hd : Divided p m F G) (hg : AnalyticAt ℝ G 0) (h0 : G 0 ≠ 0)
    (hi : ∀ᶠ r : ℝ in 𝓝 0, (G (Complex.mk 0 r)).re = 0) :
    ¬ Reaches F p b := by
  have ho : orientation p.swap b m ≠ 0 :=
    mul_ne_zero (sign_ne _) (pow_ne_zero _ (sign_ne _))
  have hv : (G 0).im ≠ 0 := fun he => h0 (Complex.ext hi.self_of_nhds he)
  rw [reaches_iff hF hz hd hg]
  apply invariant (analyticAt_const.smul hg)
  · simpa using mul_ne_zero ho hv
  filter_upwards [hi] with r hr
  simp [hr]

theorem single (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hd : Divided p m F G) (hg : AnalyticAt ℝ G 0) (h0 : G 0 = 0)
    {r : ℂ → ℝ} (hr : AnalyticAt ℝ r 0)
    (he : ∀ᶠ w in 𝓝 0, (endpoint p b m G w).re = w.re * r w)
    (hi : ∀ᶠ w in 𝓝 0, endpoint p b m G w = 0 → w = 0)
    (hn : r 0 ≠ 0 ∨ fderiv ℝ (fun w => (endpoint p b m G w).im) 0 Complex.I ≠ 0) :
    Reaches F p b ↔ 0 < r 0 ∨ (r 0 = 0 ∧
      ∃ ψ, Nullcline (fun w => (endpoint p b m G w).im) ψ ∧
        ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < r (graph ψ x)) := by
  have ha : AnalyticAt ℝ (orientation p.swap b m • G) 0 := analyticAt_const.smul hg
  rw [singular hF hz hd hg h0]
  have hA : AnalyticAt ℝ (endpoint p b m G) 0 := (analytic_reflected b ha).neg
  exact single_iff hA hr (by simp [endpoint,reflected,h0]) he hi hn

/-- For any prescribed direction and side, one may use every representative
of the maximally divided Taylor germ. -/
theorem reaches_maximal (hF : Named A F) (ha : A ≠ 0) (hz : F 0 = 0) :
    Reaches F p b ↔
      ∀ m G, BlowupJet.Leading m (BlowupJet.numerator p.swap p.center A) →
        Named (child A p m) G → Divided p m F G →
        Arrives (orientation p.swap b m • G) (sign b) := by
  constructor
  · exact fun h _ _ _ hg hd => (reaches_iff hF.analytic hz hd hg.analytic).mp h
  intro h
  obtain ⟨m,G,hm,hg,hd⟩ := hF.divide ha p
  exact (reaches_iff hF.analytic hz hd hg.analytic).mpr (h m G hm hg hd)

theorem characteristic_sides (hF : Named A F) (ha : A ≠ 0) (hz : F 0 = 0) :
    Characteristic F ↔ ∃ (p : Chart) (b : Bool) (m : ℕ) (G : ℂ → ℂ),
      BlowupJet.Leading m (BlowupJet.numerator p.swap p.center A) ∧
      Named (child A p m) G ∧ Divided p m F G ∧
      Arrives (orientation p.swap b m • G) (sign b) := by
  rw [characteristic_reaches hF.analytic hz]
  constructor
  · rintro ⟨p,b,h⟩
    obtain ⟨m,G,hm,hg,hd⟩ := hF.divide ha p
    exact ⟨p,b,m,G,hm,hg,hd,(reaches_iff hF.analytic hz hd hg.analytic).mp h⟩
  rintro ⟨p,b,m,G,_,hg,hd,h⟩
  exact ⟨p,b,(reaches_iff hF.analytic hz hd hg.analytic).mpr h⟩

end Plane.BlowupLift
