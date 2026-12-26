import Plane.JointDataAux
import Plane.CrossDataTube
import Plane.CrossDataEval

/-! # An effective numerator after clearing the angular denominator -/
noncomputable section
namespace Plane.Joint
open Approx Euler.Net Evolution
open Escape (coords Formula)

structure PairReady (f : ℕ → Pt → ℂ) : Prop where
  re : Ready (fun e p => (f e p).re)
  im : Ready (fun e p => (f e p).im)

namespace PairReady
variable {f g : ℕ → Pt → ℂ}

theorem scalar {h : ℕ → Pt → ℝ} (hh : Ready h) : PairReady (fun e p => (h e p : ℂ)) :=
  ⟨hh,by simpa using Ready.num 0⟩

theorem imag : PairReady (fun _ _ => Complex.I) :=
  ⟨by simpa using Ready.num 0,by simpa using Ready.num 1⟩

theorem add (hf : PairReady f) (hg : PairReady g) : PairReady (fun e p => f e p + g e p) :=
  ⟨hf.re.add hg.re,hf.im.add hg.im⟩

theorem sub (hf : PairReady f) (hg : PairReady g) : PairReady (fun e p => f e p - g e p) :=
  ⟨hf.re.sub hg.re,hf.im.sub hg.im⟩

theorem mul (hf : PairReady f) (hg : PairReady g) : PairReady (fun e p => f e p * g e p) :=
  ⟨(hf.re.mul hg.re).sub (hf.im.mul hg.im),(hf.re.mul hg.im).add (hf.im.mul hg.re)⟩

theorem sqr (hf : PairReady f) : PairReady (fun e p => (f e p)^2) := by
  simpa only [sq] using hf.mul hf

theorem component (hf : PairReady f) (j : Fin 2) : Ready (fun e p => coords (f e p) j) := by
  fin_cases j
  · exact hf.re
  · exact hf.im

end PairReady

variable {U V : ℕ → ℕ → Prop} {H : Formula} {K : ℕ → ℝ → ℝ}

def innerPart (H : Formula) (K : ℕ → ℝ → ℝ) (i : ℕ) (p : Pt) :=
  let z := invPoint (coords.symm p)
  numerator (K i.unpair.2 (t p) - 1) (Real.exp (-4*t p)) (Real.exp (-8*t p)) z
    (aux H i.unpair.1 z)

theorem innerPart_ready (hh : BandScore U H) (hk : Cross.Classified V K) :
    PairReady (innerPart H K) := by
  have h₁ : Ready (fun _ _ => 1) := by simpa using Ready.num 1
  have height : Ready (fun i p => K i (t p)) :=
    ⟨reciprocal.regular weight hk.formula,hk.literal.evaluable Ready.radius.eval⟩
  have h := PairReady.scalar
    ((height.reindex (Primrec.snd.comp Primrec.unpair) Nat.unpair_right_le).sub h₁)
  have pulse (m : ℕ) : Ready (fun _ p => Real.exp (-(m:ℝ)*t p)) := by
    have ht := (Ready.num m).neg.mul Ready.radius
    exact ⟨ht.tube.exp_nonpos weight (fun e p hp => mul_nonpos_of_nonpos_of_nonneg
      (by simp) (weight.nonneg e p hp)),ht.eval.exp⟩
  have hr : Ready (fun _ p => Real.exp (-4*t p)) := by simpa using pulse 4
  have hs : Ready (fun _ p => Real.exp (-8*t p)) := by simpa using pulse 8
  have hz : PairReady (fun _ p => invPoint (coords.symm p)) := by
    have hm (j : Fin 2) : Ready (fun _ p => coords (invPoint (coords.symm p)) j) := by
      simpa only [image_eq] using image_ready j
    exact ⟨hm 0,hm 1⟩
  have hv : PairReady (fun i p => aux H i.unpair.1 (invPoint (coords.symm p))) :=
    ⟨aux_ready hh 0,aux_ready hh 1⟩
  have r := PairReady.scalar hr
  exact (h.mul ((h.sqr.mul hv).sub (r.mul hz))).add
    ((((r.add h.sqr).mul (PairReady.scalar hs)).mul PairReady.imag).mul hz)

end Plane.Joint
