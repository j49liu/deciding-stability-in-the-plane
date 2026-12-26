import Plane.FoliateWalk

/-! # The promise at a prescribed remaining depth -/
noncomputable section
namespace Plane.Foliate
open AlgebraicSeries BlowupJet
open Resolve (Expansion)

def Valid (z : Bool) (n : ℕ) (Y : State → Prop) :=
  ∀ {e A F}, Coefficients machine e A → Expansion A F → Alone F →
    ∀ b x y r i j : Bool, (x = true ↔ Inv A false) →
      (b = true → (y = true ↔ Inv A true)) → Level n A F b →
      (Y ((b,x,y,e),r,i,j) ↔ answer z (Incoming F (sign r) (region b i j)))

def Endpoint (z : Bool) (Z : State → Prop) :=
  ∀ {e A F}, Coefficients machine e A → Expansion A F → Alone F →
    ∀ b x y r i j : Bool, (x = true ↔ Inv A false) →
      (b = true → (y = true ↔ Inv A true)) → Terminal A b →
      (Z ((b,x,y,e),r,i,j) ↔ answer z (Incoming F (sign r) (region b i j)))

end Plane.Foliate
