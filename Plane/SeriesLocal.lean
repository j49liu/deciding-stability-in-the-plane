import Plane.SeriesOracleUniversal
import Plane.PoleDecidePoint
import Plane.TaylorStability
import Plane.ReflectResult

/-! # Local predictions and the rotation test on rational Taylor programs

Each exact rational output gives a pair of algebraic names. The local
algorithm reads only the coefficient graph. The tail program may be
ignored because convergence is part of the promise.
-/

noncomputable section
namespace Plane.Euler.Net.Series
open Plane.AlgebraicSeries
open Plane.Evolution.PolynomialChart.Rational (rationalName rationalName_pr rationalName_val)
open Escape (coords)

private def labels (u : ℕ) : Isolates.Coeff :=
  (rationalName (unpack u).1,rationalName (unpack u).2)

private theorem labels_pr : Primrec labels :=
  (rationalName_pr.comp (Primrec.fst.comp unpack_pr)).pair
    (rationalName_pr.comp (Primrec.snd.comp unpack_pr))

private theorem vector_labels (u : ℕ) : vector (labels u) = pt u := by
  simp [vector,labels,pt]

def localGraph : Isolates.Graph :=
  fun e i j a => ∃ u, decoder.coeff e i j u ∧ labels u = a

theorem localGraph_re : Isolates.Enumerable localGraph := by
  unfold Isolates.Enumerable localGraph
  apply enum_exists
  have hx := Primrec.fst (α := ℕ × ℕ × ℕ × Isolates.Coeff) (β := ℕ)
  have hy := Primrec.snd.comp hx
  have hz := Primrec.snd.comp hy
  have hc := pre (P := fun z : ℕ × ℕ × ℕ × ℕ => decoder.coeff z.1 z.2.1 z.2.2.1 z.2.2.2)
    decoder.coeff_re ((Primrec.fst.comp hx).pair
      ((Primrec.fst.comp hy).pair ((Primrec.fst.comp hz).pair .snd)))
  have ha := (Primrec.eq.comp (labels_pr.comp .snd) (Primrec.snd.comp hz)).computablePred.to_re
  exact both hc ha

theorem Accepts.untailed {e : ℕ} {F : Pt → Pt} (h : Accepts e F) :
    ∃ A, Guess.Untailed localGraph e A F := by
  obtain ⟨hz,A,hA⟩ := h
  refine ⟨A,⟨?_,?_⟩,hz,Filter.Eventually.of_forall hA.represents⟩
  · intro i j
    obtain ⟨u,hu⟩ := hA.get i j
    exact ⟨_,u,hu,rfl⟩
  · rintro i j _ ⟨u,hu,rfl⟩
    exact (vector_labels u).trans (hA.exactCoeff i j u hu)

variable {D : ℕ → Prop} {X : ℕ → ℂ → ℂ}

theorem local_predictions (h : ∀ e, D e → Accepts e (pointField (X e)))
    (hn : Nonaccumulation) : Guess.Predictions D X :=
  Guess.all_predictions localGraph_re (fun e he => (h e he).untailed) hn

theorem local_strict (h : ∀ e, D e → Accepts e (pointField (X e)))
    (hl : ∀ e, D e → Focal.Input.Linear (X e)) : Focal.Input.Strict D X :=
  Focal.Input.taylor localGraph_re (fun e he => (h e he).untailed) hl

theorem local_representatives :
    ∃ X : ℕ → ℂ → ℂ, ∀ e, Domain e → Accepts e (pointField (X e)) := by
  have h (e : ℕ) : ∃ F : ℂ → ℂ, Domain e → Accepts e (pointField F) := by
    by_cases h : Domain e
    · obtain ⟨V,hV⟩ := h
      refine ⟨coords.symm ∘ V ∘ coords,fun _ => ?_⟩
      rw [show pointField (coords.symm ∘ V ∘ coords) = V by ext z; simp [pointField]]
      exact hV
    · exact ⟨0,fun hd => (h hd).elim⟩
  exact Classical.axiomOfChoice h

end Plane.Euler.Net.Series
