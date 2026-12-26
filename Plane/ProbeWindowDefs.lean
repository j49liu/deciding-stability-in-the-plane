import Plane.CycleDefs
import Plane.NetPoints

/-! # Rational return windows on a fixed compact square -/
noncomputable section
namespace Plane.Probe.Window
open Euler.Net Scalar.Numeric Plane.Cycle

abbrev NetPair := QCode × QCode
abbrev Tuple := (NetPair × NetPair) × QCode × QCode × QCode × QCode

def a (c : Tuple) := val c.2.1
def b (c : Tuple) := val c.2.2.1
def p (c : Tuple) := val c.2.2.2.1
def q (c : Tuple) := val c.2.2.2.2

def line (c : Tuple) : Line :=
  (⟨val c.1.1.1,val c.1.1.2⟩,⟨val c.1.2.1,val c.1.2.2⟩)

def r (c : Tuple) (x : Pt) := ((x 0+1)/2)*(q c - p c) + p c
def u (x : Pt) := (x 1+1)/2
def t (c : Tuple) (x : Pt) := a c + u x * (b c - a c)
def s (c : Tuple) (x : Pt) := u x * b c

def Guard (c : Tuple) := 0 < a c ∧ a c < b c

theorem guard_pr : PrimrecPred Guard := by
  have ha : Primrec (fun c : Tuple => c.2.1) := Primrec.fst.comp .snd
  have hb : Primrec (fun c : Tuple => c.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  exact ((ltQ_pr.comp (.const (natQ 0)) ha).and (ltQ_pr.comp ha hb)).of_eq
    fun _ => by simp [ltQ_iff,Guard,a,b]

variable (f : Evolution ℂ) (F : ℂ → ℂ) (U : Set ℂ)

def Along (l : Line) (v : ℝ) := f.live l.1 v ∧ f.run l.1 v ∈ U
def Start (l : Line) (v : ℝ) := f.live l.1 v ∧ H f l v < 0
def Stop (l : Line) (v : ℝ) := f.live l.1 v ∧ 0 < H f l v
def Normal (l : Line) (v : ℝ) := f.live l.1 v ∧ 0 < speed F l.2 (f.run l.1 v)
def Left (l : Line) (v : ℝ) := f.live l.1 v ∧ (H f l v ≠ 0 ∨ D f l v < 0)
def Right (l : Line) (v : ℝ) := f.live l.1 v ∧ (H f l v ≠ 0 ∨ 0 < D f l v)

def Body (c : Tuple) (x : Pt) :=
  let l := move (line c) (r c x)
  l.1 ≠ 0 ∧ l.2 ≠ 0 ∧ Along f U l (s c x) ∧ Start f l (a c) ∧ Stop f l (b c) ∧
    Normal f F l (t c x) ∧ Left f (move (line c) (p c)) (t c x) ∧
    Right f (move (line c) (q c)) (t c x)

def Check (c : Tuple) (x : Pt) := Guard c ∧ Body f F U c x

end Plane.Probe.Window
