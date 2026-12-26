import Plane.TaylorArmCode

/-! # Correctness of the Taylor programs for the jet tests -/
noncomputable section
namespace Plane.Foliate
open Euler.Net Filter Topology AlgebraicSeries
open Escape (coords)
open TaylorAlg
open TaylorSign (Query Represents)

theorem TaylorAlg.Named.congr {e : ℕ} {f g : Pt → ℝ} (h : Named e f) (hg : f =ᶠ[𝓝 0] g) :
    Named e g := by
  obtain ⟨A,F,he,hf,hh⟩ := h
  exact ⟨A,F,he,hf,(hh.and hg).mono fun _ ht => ht.1.trans ht.2⟩

namespace TaylorArm
variable {A : Resolve.Jet} {e : ℕ} {X : ℂ → ℂ}

theorem jet_correct (he : Coefficients BlowupJet.machine e A)
    (hf : Resolve.Expansion A (pointField X)) (ha : AnalyticAt ℝ X 0) (s n : ℕ) (i : Fin 2) :
    Named (jet e s n i) (comp (Sector.diff X (Chain.slope s) n) i) := by
  induction n with
  | zero =>
    simpa only [jet,Function.iterate_zero_apply,show Sector.diff X (Chain.slope s) 0 = X
      from funext (Sector.diff_zero X _)] using component he hf i
  | succ n ih =>
    rw [jet,Function.iterate_succ_apply']
    apply (ih.dx.add (ih.dy.mul (named_num s))).congr
    have ht : Tendsto coords.symm (𝓝 0) (𝓝 0) := by
      simpa using (coords.symm.continuousAt (x := 0)).tendsto
    filter_upwards [differential (Sector.diff_analytic ha (Chain.slope s) n) i,
      ht.eventually ha.eventually_analyticAt] with z hz h
    specialize hz (Chain.slope s)
    change _ = coords (Sector.diff X (Chain.slope s) (n+1) (coords.symm z)) i
    rw [Sector.diff_succ h,← hz]
    simp [Chain.slope]

theorem matrix_correct (he : Coefficients BlowupJet.machine e A)
    (hf : Resolve.Expansion A (pointField X)) (ha : AnalyticAt ℝ X 0) (s n : ℕ) (i : Fin 2) :
    Named (matrix e s n i) (comp (fun z => fderiv ℝ (Sector.diff X (Chain.slope s) n) z
      (Sector.diff X (Chain.slope s) (n+1) z)) i) := by
  have hj := jet_correct he hf ha s
  apply (((hj n i).dx.mul (hj (n+1) 0)).add ((hj n i).dy.mul (hj (n+1) 1))).congr
  filter_upwards [differential (Sector.diff_analytic ha (Chain.slope s) n) i] with z hz
  exact hz _

theorem mag_correct {c : Fin 2 → ℕ} (h : ∀ i, Named (c i) (comp X i)) :
    Named (mag c) (fun z => Complex.normSq (X (coords.symm z))) :=
  ((h 0).mul (h 0)).add ((h 1).mul (h 1))

theorem radial_correct {c : Fin 2 → ℕ} (h : ∀ i, Named (c i) (comp X i)) :
    Named (radial c) (fun z => inner ℝ (coords.symm z) (X (coords.symm z))) := by
  apply (((named_coord 0).choose_spec.mul (h 0)).add
    ((named_coord 1).choose_spec.mul (h 1))).congr
  filter_upwards with z
  simp [Complex.inner,comp,pointField]
  ring

end TaylorArm
end Plane.Foliate
