import Plane.LocalQuery
import Plane.ShearPolynomialTests
import Plane.SlitDual

/-! # Single-query reductions for analytic germs

The analytic argument uses first returns only on the monodromic branch.
Neither nonaccumulation nor a bound on the number of cycles enters.
-/

noncomputable section
namespace Plane.LocalQuery
open AlgebraicSeries LocalFlow Filter Topology Search

variable {F G : ℂ → ℂ} {D : ℕ → Prop} {V : ℕ → ℂ → ℂ} {index : ℕ → ℕ}

private theorem transfer {X : ℂ → ℂ} (hl : LocallyLipschitz X) (he : X =ᶠ[𝓝 0] F) :
    (ODE.LS X ↔ ODE.LS F) ∧ (ODE.LAS X ↔ ODE.LAS F) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp he
  exact stability hl hr (fun _ hz => h (by simpa using hz))

theorem congr (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0) (he : F =ᶠ[𝓝 0] G) :
    (ODE.LS F ↔ ODE.LS G) ∧ (ODE.LAS F ↔ ODE.LAS G) := by
  obtain ⟨M⟩ := Sector.model ha hz
  obtain ⟨hs,ht⟩ := transfer M.lip M.eq
  obtain ⟨hu,hv⟩ := transfer M.lip (M.eq.trans he)
  exact ⟨hs.symm.trans hu,ht.symm.trans hv⟩

/-- Reversal is required only near zero. The two codes can use unrelated
extensions of their analytic germs. -/
theorem dual (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hm : Monodromic F)
    (he : G =ᶠ[𝓝 0] -F) :
    (ODE.LS F ↔ ¬ ODE.LAS G) ∧ (ODE.LAS F ↔ ¬ ODE.LS G) := by
  obtain ⟨M⟩ := Sector.model ha hz
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp M.eq
  have hm' : Monodromic M.F := hm.transfer hr (fun _ ht => hh (by simpa using ht))
  have hb : M.back.Solves (-M.F) := evolution_solves_lip M.lip.neg (by simp [M.zero])
  obtain ⟨R,hR,hi⟩ := hm'.1
  obtain ⟨h₁,h₂⟩ := Monodromy.dual M.reverses M.solves hb M.lip M.zero (ha.congr M.eq.symm)
    hR hi (absent M.reverses M.solves hm'.2.1) (absent M.reverses.symm hb hm'.2.2)
  have hf : ODE.Realizes M.flow M.F := realizes_lip M.lip M.zero
  have hd : ODE.Realizes M.back (-M.F) := realizes_lip M.lip.neg (by simp [M.zero])
  obtain ⟨hs,ht⟩ := transfer M.lip M.eq
  obtain ⟨hu,hv⟩ := transfer M.lip.neg (M.eq.neg.trans he.symm)
  rw [← hs,← ht,← hu,← hv,← hf.ls,← hf.las,← hd.ls,← hd.las]
  exact ⟨h₁,by simpa using (not_congr h₂).symm⟩

def Both (D : ℕ → Prop) (V : ℕ → ℂ → ℂ) (index : ℕ → ℕ) :=
  OneQueryOn D (fun e => ODE.LS (V e)) (fun e => ODE.LAS (V e)) index ∧
    OneQueryOn D (fun e => ODE.LAS (V e)) (fun e => ODE.LS (V e)) index

theorem Both.of_reverse (hi : Computable index) (hv : ∀ e, D e → D (index e))
    (he : ∀ e, D e → V (index e) =ᶠ[𝓝 0] -V e)
    (ha : ∀ e, D e → AnalyticAt ℝ (V e) 0) (hz : ∀ e, D e → V e 0 = 0)
    (hm : DecidesOn D (fun e => Monodromic (V e)))
    (hd : DecidesOn (fun e => D e ∧ ¬ Monodromic (V e)) (fun e => ODE.LS (V e)) ∧
      DecidesOn (fun e => D e ∧ ¬ Monodromic (V e)) (fun e => ODE.LAS (V e))) :
    Both D V index :=
  ⟨OneQueryOn.branch hi hv hm hd.1 (fun e h ho => (dual (ha e h) (hz e h) ho (he e h)).1),
    OneQueryOn.branch hi hv hm hd.2 (fun e h ho => (dual (ha e h) (hz e h) ho (he e h)).2)⟩

theorem Both.decidable_iff (h : Both D V index) :
    DecidesOn D (fun e => ODE.LS (V e)) ↔ DecidesOn D (fun e => ODE.LAS (V e)) :=
  ⟨h.2.decides,h.1.decides⟩

theorem Both.relative (h : Both (fun _ => True) V index) :
    Relative (fun e => ODE.LS (V e)) (fun e => ODE.LAS (V e)) ∧
    Relative (fun e => ODE.LAS (V e)) (fun e => ODE.LS (V e)) :=
  ⟨h.1.relative,h.2.relative⟩

end Plane.LocalQuery
