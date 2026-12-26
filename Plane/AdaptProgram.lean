import Plane.AdaptScan

/-! # A recursive test for the adapted depth -/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet
open Focal.Exact (algebraicNames)
open Resolve (Jet)
open Eigen (Input)
open Classical

variable {A : Jet} {e n : ℕ} {b x y : Bool} {Y Z : Input → Prop}

theorem adapt_children_iff (hY : Correct Y (AdaptDepth n)) (he : Coefficients machine e A)
    (hx : x = true ↔ Inv A false) (hy : b = true → (y = true ↔ Inv A true)) :
    children Y (b,x,y,e) ↔ Everywhere A (fun s c B => AdaptDepth n B (old b s c)) := by
  apply adapt_scan_iff he
  · intro s r m hr hl
    cases s
    · have hh := Decision.check_spec (s := false) (Q := AdaptDepth n) (Y := Y)
        (p := (b,y,e,r)) hY he hy hl
      have hc : decide (Eigen.Corner (b,y,e,r)) = old b false (algebraicNames.val r) := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_iff]
        simp [Eigen.Corner,old]
      rw [hc] at hh
      exact hh
    · have hh := Decision.check_spec (s := true) (Q := AdaptDepth n) (Y := Y)
        (p := (true,x,e,r)) hY he (fun _ => hx) hl
      have hc : decide (Eigen.Corner (true,x,e,r)) = old b true (algebraicNames.val r) := by
        simp [Eigen.Corner,old,hr rfl]
      rw [hc] at hh
      exact hh
  · intro c B hc ht
    simpa [old,hc] using AdaptDepth.adapted ht n

theorem adapt_iterate_correct (hZ : Correct Z Adapted) (n : ℕ) :
    Correct ((extend Z)^[n] Z) (AdaptDepth n) := by
  induction n with
  | zero => exact hZ
  | succ n ih =>
    intro e A he b x y hx hy
    rw [Function.iterate_succ_apply',extend,hZ he b x y hx hy,adapt_children_iff ih he hx hy]
    rfl

theorem adapt_root_correct (hY : Correct Y (AdaptDepth n)) (he : Coefficients machine e A) :
    atRoot Y e ↔ Everywhere A (fun _ _ B => AdaptDepth n B false) := by
  apply adapt_scan_iff he
  · intro s r m _ hl
    have hh := Decision.check_spec (s := s) (Q := AdaptDepth n) (Y := Y)
      (p := (false,false,e,r)) hY he (by simp [Decision.Old]) hl
    simpa [Eigen.Corner] using hh
  · exact fun _ _ _ ht => AdaptDepth.adapted ht n

end Plane.Foliate
