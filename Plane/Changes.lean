import Plane.ChangeFamily
import Plane.ReturnChangesDiagonal

/-! # The polynomial family defeats every computably bounded prediction -/
namespace Plane.Horizontal
open Return.Changes Filter

theorem computable_prediction :
    Computable₂ stream ∧ ∀ e, ∀ᶠ t in atTop, (stream e t = true ↔ ODE.LS (F e)) :=
  ⟨stream_pr.to_comp,fun e => (settles e).mono fun t ht => by rw [outcome,ht]⟩

theorem no_revision_bound {p : ℕ → ℕ → Bool} (hp : Computable₂ p)
    (hc : ∀ e, ∀ᶠ t in atTop, (p e t = true ↔ ODE.LS (F e)))
    {B : ℕ → ℕ} (hb : Computable B) : ∃ e, B e < (flips (p e)).ncard := by
  apply exceeds hp _ hb
  intro e
  filter_upwards [hc e] with t ht
  rw [outcome] at ht
  exact Bool.eq_iff_iff.mpr ht

end Plane.Horizontal
