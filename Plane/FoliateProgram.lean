import Plane.FoliateScan
import Plane.FoliateDepth

/-! # Correctness of the search at each proposed depth -/
noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries BlowupJet
open Focal.Exact (algebraicNames)
open Resolve (Jet)
open Eigen (Input)
open Classical

def Correct (Y : Input → Prop) (Q : Jet → Bool → Prop) :=
  ∀ {e A}, Coefficients machine e A → ∀ b x y : Bool, (x = true ↔ Inv A false) →
    (b = true → (y = true ↔ Inv A true)) → (Y (b,x,y,e) ↔ Q A b)

def children (Y : Input → Prop) (p : Input) :=
  Scan p.2.2.2 (fun s r => Eigen.check s Y (request s (p,r)))

def atRoot (Y : Input → Prop) (e : ℕ) :=
  Scan e (fun s r => Eigen.check s Y (false,false,e,r))

def extend (Z Y : Input → Prop) (p : Input) := Z p ∨ children Y p

variable {A : Jet} {e n : ℕ} {b x y : Bool} {Y Z : Input → Prop}

theorem children_iff (hY : Correct Y (Depth n)) (he : Coefficients machine e A)
    (hx : x = true ↔ Inv A false) (hy : b = true → (y = true ↔ Inv A true)) :
    children Y (b,x,y,e) ↔ Everywhere A (fun s c B => Depth n B (old b s c)) := by
  apply scan_iff he
  · intro s r m hr hl
    cases s
    · have hh := Decision.check_spec (s := false) (Q := Depth n) (Y := Y)
        (p := (b,y,e,r)) hY he hy hl
      have hc : decide (Eigen.Corner (b,y,e,r)) = old b false (algebraicNames.val r) := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_iff]
        simp [Eigen.Corner,old]
      rw [hc] at hh
      exact hh
    · have hh := Decision.check_spec (s := true) (Q := Depth n) (Y := Y)
        (p := (true,x,e,r)) hY he (fun _ => hx) hl
      have hc : decide (Eigen.Corner (true,x,e,r)) = old b true (algebraicNames.val r) := by
        simp [Eigen.Corner,old,hr rfl]
      rw [hc] at hh
      exact hh
  · intro c B hc ht
    simpa [old,hc] using Depth.terminal ht n

theorem iterate_correct (hZ : Correct Z Terminal) (n : ℕ) :
    Correct ((extend Z)^[n] Z) (Depth n) := by
  induction n with
  | zero => exact hZ
  | succ n ih =>
    intro e A he b x y hx hy
    rw [Function.iterate_succ_apply',extend,hZ he b x y hx hy,children_iff ih he hx hy]
    rfl

theorem root_correct (hY : Correct Y (Depth n)) (he : Coefficients machine e A) :
    atRoot Y e ↔ Everywhere A (fun _ _ B => Depth n B false) := by
  apply scan_iff he
  · intro s r m _ hl
    have hh := Decision.check_spec (s := s) (Q := Depth n) (Y := Y)
      (p := (false,false,e,r)) hY he (by simp [Decision.Old]) hl
    simpa [Eigen.Corner] using hh
  · exact fun _ _ _ ht => Depth.terminal ht n

end Plane.Foliate
