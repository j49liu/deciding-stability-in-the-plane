import Plane.ProbeWindowDefs

/-! # The tuple of natural codes represents every rational window -/
noncomputable section
namespace Plane.Probe.Window
open Euler.Net Scalar.Numeric Plane.Cycle

def toRat (n : QCode) : ℚ := ((n.1:ℚ)-n.2.1)/(n.2.2+1)
def ofRat (v : ℚ) : QCode := (v.num.toNat,(-v.num).toNat,v.den-1)

@[simp] theorem coe_toRat (n : QCode) : ((toRat n):ℝ) = val n := by
  simp [toRat,val]

@[simp] theorem toRat_ofRat (v : ℚ) : toRat (ofRat v) = v := by
  have h := congrArg (fun k : ℤ => (k : ℝ)) (Int.toNat_sub_toNat_neg v.num)
  simp only [Int.cast_sub,Int.cast_natCast] at h
  apply Rat.cast_injective (α := ℝ)
  rw [coe_toRat,ofRat,val,Rat.cast_def,Nat.cast_pred v.den_pos,sub_add_cancel,h]

def toCode (c : Tuple) : Plane.Cycle.Code :=
  (((toRat c.1.1.1,toRat c.1.1.2),(toRat c.1.2.1,toRat c.1.2.2)),
    toRat c.2.1,toRat c.2.2.1,toRat c.2.2.2.1,toRat c.2.2.2.2)

def ofCode (k : Plane.Cycle.Code) : Tuple :=
  (((ofRat k.1.1.1,ofRat k.1.1.2),(ofRat k.1.2.1,ofRat k.1.2.2)),
    ofRat k.2.1,ofRat k.2.2.1,ofRat k.2.2.2.1,ofRat k.2.2.2.2)

@[simp] theorem toCode_ofCode (k : Plane.Cycle.Code) : toCode (ofCode k) = k := by
  simp only [toCode,ofCode,toRat_ofRat]

theorem line_decode (c : Tuple) : decode (toCode c).1 = line c := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [line,decode,toCode]

theorem cert_iff (f : Evolution ℂ) (F : ℂ → ℂ) (U : Set ℂ) (c : Tuple) :
    Cert f F U (toCode c) ↔ Plane.Cycle.Test f F U (a c) (b c) (p c) (q c) (line c) := by
  rw [Cert,line_decode]
  simp only [toCode,coe_toRat,a,b,p,q]

end Plane.Probe.Window
