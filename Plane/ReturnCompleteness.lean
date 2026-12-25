import Plane.ReturnCutoff
import Plane.Cofinite

/-!
# Completeness for returns realizing the angular cutoff

The score exists independently of any flow data. The remaining hypotheses
concern one-turn solutions of the polar equation and access to a section.
-/

namespace Plane.Return.Cutoff
open Scalar Rates Rates.Universal Plane.Index

def Shifted (e n : ℕ) := U e (n-1)

theorem shifted_score : ∃ H, BandScore Shifted H := by
  apply bandScore
  have hu : REPred (fun p : ℕ × ℕ => U p.1 p.2) := enumerable
  have hp : Primrec (fun p : ℕ × ℕ => (p.1,p.2-1)) :=
    Primrec.fst.pair (Primrec.nat_sub.comp .snd (.const _))
  have hh := Partrec.comp hu hp.to_comp
  exact hh

variable {E : Type*} [NormedAddCommGroup E]
    {H : ℕ → ℝ → ℝ → ℝ} {f : ℕ → Evolution E} {P : ℕ → ℝ → ℝ} {a : ℕ → ℝ}

theorem plus_complete (hs : BandScore Shifted H)
    (s : ∀ e, Section (f e) (P e) (a e))
    (h : ∀ e, Turn 1 (b (H e)) (a e) (P e)) :
    Complete PiThree fun e => (f e).LS := by
  have he : (fun e => (f e).LS) = (fun e => ¬ Index.Cofinite e) := by
    funext e
    apply propext
    rw [(s e).ls_iff,((classification hs (s e).germ (h e)).1 one_pos).1]
    simp only [Shifted,Nat.add_sub_cancel]
    rfl
  exact he.symm ▸ coinfinite_complete

theorem minus_complete (hs : BandScore Shifted H)
    (s : ∀ e, Section (f e) (P e) (a e))
    (h : ∀ e, Turn (-1) (b (H e)) (a e) (P e)) :
    (∀ e, (f e).LS) ∧ Complete SigmaThree fun e => (f e).LAS := by
  have hc := fun e => (classification hs (s e).germ (h e)).2 neg_one_lt_zero
  refine ⟨fun e => (s e).ls_iff.mpr (hc e).1,?_⟩
  have he : (fun e => (f e).LAS) = Index.Cofinite := by
    funext e
    apply propext
    rw [(s e).las_iff,(hc e).2]
    simp only [Shifted,Nat.add_sub_cancel]
    rfl
  exact he.symm ▸ cofinite_complete

end Plane.Return.Cutoff
