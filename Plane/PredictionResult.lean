import Plane.PredictionIndex
import Plane.PredictionSmooth
import Plane.FocusAnalytic

/-! # A single elementary family realizes every convergent binary prediction -/
noncomputable section
namespace Plane.Return.Focus
open Scalar Filter Set
open scoped ContDiff

def Promised (R : Bool → ℝ → ℝ) (b : Bool) : Prop :=
  ∃ h : Model R, (Near fun r => if b then h.P r < r else r < h.P r) ∧
    {C | Periodic h.flow C}.Finite ∧ (ODE.LS (field R) ↔ b = true) ∧
    (ODE.LAS (field R) ↔ b = true)

theorem reduction :
    ∃ S H, UniversalScores S H ∧
      (∀ e, let R := score (S e) (H e)
            ContDiff ℝ ∞ (field R) ∧
            (∀ n, iteratedFDeriv ℝ n (field R) 0 =
              iteratedFDeriv ℝ n (fun z : ℂ => Complex.I*z) 0) ∧
            (∀ z, (field R z = 0 ↔ z = 0) ∧
              ∃ X, X 0 = z ∧ IsIntegralCurve X (fun _ => field R))) ∧
      ∀ p : ℕ → ℕ → Bool, Computable₂ p → ∃ k : ℕ → ℕ, Primrec k ∧ ∀ e b,
        (∀ᶠ n in atTop, p e n = b) → Promised (score (S (k e)) (H (k e))) b := by
  obtain ⟨S,H,h⟩ := universal_scores
  have hc (e : ℕ) : ContDiff ℝ 1 (coeff (score (S e) (H e))) :=
    (flat_coeff h.marker h.penalty h.nonneg e).1.of_le (by simp)
  refine ⟨S,H,h,fun e => ?_,fun p hp => ?_⟩
  · obtain ⟨hd,hj⟩ := common_jet h.marker h.penalty h.nonneg e
    refine ⟨hd,hj,fun z => ⟨sole _ z,?_⟩⟩
    have m : Model (score (S e) (H e)) :=
      ⟨fun i x => (sub_le_self _ (h.nonneg e i x).2).trans
        (value_lt_one (h.nonneg e i x).1).le,hc e⟩
    obtain ⟨X,hX,hX',_⟩ := m.complete z
    exact ⟨X,hX,hX'⟩
  · obtain ⟨k,hk,h₁⟩ := h.represents p hp
    refine ⟨k,hk,fun e b hb => ?_⟩
    have hs := h₁ e
    exact ⟨hs.model (hc _),hs.displacement (hc _) hb,hs.finite_periodic (hc _) hb
      (score_extension h.marker h.penalty h.nonneg _),hs.classification (hc _) hb⟩

end Plane.Return.Focus
