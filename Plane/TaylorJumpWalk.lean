import Plane.TaylorJumpFinite
import Plane.ShearWalkExtra

/-! # Finitely many recursive calls in the signed chart search -/

namespace Plane.Jump
open Foliate BlowupJet

variable {D : Type}

theorem gather_finite {β : Type} (z : Bool) (e : ℕ)
    {P : (β → Prop) → Bool → ℕ → Bool → Prop}
    (hp : ∀ s k u, FiniteUse (fun Y => P Y s k u)) :
    FiniteUse (fun Y => gather z e (P Y)) := by
  unfold gather
  apply FiniteUse.exists
  intro m
  apply FiniteUse.exists
  intro L
  apply FiniteUse.exists
  intro w
  apply FiniteUse.both (FiniteUse.const _)
  apply FiniteUse.both (FiniteUse.const _)
  cases z
  · simp only [Bool.false_eq_true,ite_false]
    apply FiniteUse.both
    · apply FiniteUse.list _ w
      intro k
      exact FiniteUse.bool (hp false k)
    exact FiniteUse.bool (hp true origin)
  simp only [ite_true]
  apply FiniteUse.either
  · apply FiniteUse.exists
    intro k
    exact (FiniteUse.const _).both (FiniteUse.exists (hp false k))
  exact FiniteUse.exists (hp true origin)

private theorem query_finite (d : D) (p : Eigen.ChildInput) (s u r v : Bool) :
    FiniteUse (fun Y : D × State → Prop => queryChild (fun q => Y (d,q)) p s u r v) := by
  unfold queryChild Eigen.check
  apply FiniteUse.exists
  intro m
  apply FiniteUse.both (FiniteUse.const _)
  apply FiniteUse.exists
  intro b
  apply FiniteUse.exists
  intro x
  exact (FiniteUse.const _).both ((FiniteUse.const _).both (FiniteUse.use _))

theorem walk_finite (z : Bool) (move : D → Bool → ℕ → D) (p : D × State) :
    FiniteUse (fun Y => walkExtra z Y move p) := by
  unfold walkExtra
  apply gather_finite
  intro s k u
  cases z
  · exact (FiniteUse.const _).either (query_finite _ _ _ _ _ _)
  exact (FiniteUse.const _).both (query_finite _ _ _ _ _ _)

theorem start_finite (z : Bool) (move : D → Bool → ℕ → D) (p : D × ℕ) :
    FiniteUse (fun Y => startExtra z Y move p) := by
  unfold startExtra
  apply gather_finite
  intro s k u
  exact query_finite _ _ _ _ _ _

end Plane.Jump
