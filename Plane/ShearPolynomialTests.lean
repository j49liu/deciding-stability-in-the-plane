import Plane.ShearPolynomial
import Plane.ShearDecision

/-!
# Local decisions and predictions on polynomial tables

The degree may vary with the input. On a nonisolated input the
asymptotic answer is always negative. The Lyapunov answer uses the
characteristic decision for finite chains.
-/
noncomputable section
namespace Plane.Chain.Table
open AlgebraicSeries Search Euler.Net Filter Return.Predictor

def Compiled (V : ℕ → ℂ → ℂ) :=
  ∃ code : ℕ → ℕ, Computable code ∧ Function.Injective code ∧ ∀ i, Input (code i) (V i)

variable {V : ℕ → ℂ → ℂ}

theorem Compiled.decide {P : (ℂ → ℂ) → Prop} (h : Compiled V)
    (hd : ∀ {D : ℕ → Prop} {W : ℕ → ℂ → ℂ},
      (∀ e, D e → Input e (W e)) → DecidesOn D (fun e => P (W e))) :
    ComputablePred (fun e => P (V e)) := by
  obtain ⟨c,hc,hi,ht⟩ := h
  obtain ⟨f,hf,he⟩ := decision_pullback (P := P) (D := fun _ => True) (V := V) hd hc hi
    (fun e _ => ht e)
  exact (Rates.bit_computable _).mp (hf.of_eq_tot (fun e => he e trivial))

private theorem reindex {α β : Type} [Primcodable α] [Primcodable β] {p : β → Prop}
    {f : α → β} (hp : REPred p) (hf : Computable f) : REPred (fun a => p (f a)) :=
  Partrec.comp hp hf

private theorem reindex_graph {g : Isolates.Graph} (hg : Isolates.Enumerable g)
    {c : ℕ → ℕ} (hc : Computable c) : Isolates.Enumerable (fun i => g (c i)) := by
  have ha : Computable (fun z : ℕ × ℕ × ℕ × Isolates.Coeff => (c z.1,z.2)) :=
    (hc.comp .fst).pair .snd
  unfold Isolates.Enumerable at hg ⊢
  have hh := reindex hg ha
  exact hh

theorem Compiled.untail (h : Compiled V) :
    ∃ g : Isolates.Graph, Isolates.Enumerable g ∧
      ∀ i, ∃ A, Guess.Untailed g i A (pointField (V i)) := by
  obtain ⟨c,hc,_,ht⟩ := h
  refine ⟨fun i => graph (c i),?_,fun i => ?_⟩
  · exact reindex_graph graph_re hc
  · obtain ⟨A,hA⟩ := (ht i).1.compile (by simp [pointField,(ht i).2])
    exact ⟨A,⟨⟨hA.get,hA.exactCoeff⟩,hA.zero,hA.represents⟩⟩

theorem Compiled.nonisolated (h : Compiled V) (hc : IncomingDecision) :
    DecidesOn (fun e => ¬ Cycle.Isolated (V e)) (fun e => ODE.LS (V e)) := by
  obtain ⟨c,hp,hi,ht⟩ := h
  exact hc.nonisolated_coded hp hi (fun e _ => ht e) (fun _ he => he)

theorem Compiled.off_monodromy (h : Compiled V) (hc : IncomingDecision) :
    DecidesOn (fun e => ¬ Monodromic (V e)) (fun e => ODE.LS (V e)) ∧
      DecidesOn (fun e => ¬ Monodromic (V e)) (fun e => ODE.LAS (V e)) := by
  have hi : DecidesOn (fun e => ¬ Monodromic (V e)) (fun e => Cycle.Isolated (V e)) := by
    obtain ⟨c,hp,hin,ht⟩ := h
    exact decision_pullback (P := Cycle.Isolated) isolation hp hin (fun e _ => ht e)
  obtain ⟨g,hg,ht⟩ := h.untail
  obtain ⟨hs,ha⟩ := Guess.off_monodromy
    (D := fun e => ¬ Monodromic (V e) ∧ Cycle.Isolated (V e)) (V := V) hg
    (fun e _ => ht e) (fun _ he => he.2) (fun _ he => he.1)
  refine ⟨by_decision hi hs (restrict_decision (h.nonisolated hc) (fun _ he => he.2)),
    by_decision hi ha (negative fun e he => ?_)⟩
  obtain ⟨_,hA⟩ := ht e
  exact hA.cases.1 he.2

theorem Compiled.predictions (h : Compiled V) (hc : IncomingDecision)
    (hp : ∀ e, Guess.PolynomialAtZero (V e)) (u : Hilbert16.ODE.Uniform) :
    Guess.Predictions (fun _ => True) V := by
  obtain ⟨g,hg,ht⟩ := h.untail
  apply Guess.split (Guess.test_of_re (Guess.isolation (V := V) hg (fun e _ => ht e)))
  · exact Guess.polynomial_isolated u hg (fun e _ => ht e) (fun _ he => he.2) (fun e _ => hp e)
  obtain ⟨s,hs,he⟩ := h.nonisolated hc
  have hc' : ComputablePred (fun e => ¬ Cycle.Isolated (V e)) :=
    (h.decide (P := Cycle.Isolated) Chain.isolation).not
  have htest : ComputablePred (fun e => ¬ Cycle.Isolated (V e) ∧ ODE.LS (V e)) := by
    classical
    have ht' := Partrec.cond hc'.decide hs (Computable.const (0:ℕ)).partrec
    apply (Rates.bit_computable _).mp
    apply ht'.of_eq_tot
    intro e
    by_cases hi : Cycle.Isolated (V e)
    · simp [Rates.bit,hi]
    · simpa [Rates.bit,hi] using he e hi
  obtain ⟨T,hT,hu⟩ := Guess.test_of_re (A := fun e => ODE.LS (V e))
    (D := fun e => True ∧ ¬ Cycle.Isolated (V e))
    ⟨_,htest.to_re,fun _ h => and_iff_right h.2⟩
  refine ⟨fun i n => (T i n,false),Primrec.pair hT (.const false),fun i hi => ?_⟩
  obtain ⟨A,hA⟩ := ht i
  filter_upwards [hu i hi] with n hn
  exact ⟨hn,by simp [hA.cases.1 hi.2]⟩

end Plane.Chain.Table

namespace Plane.Evolution.PolynomialChart.Rational
open Search AlgebraicSeries
open Chain.Table (Compiled)

theorem polynomial_isolation :
    ComputablePred (fun e => Cycle.Isolated (polynomial e)) :=
  Compiled.decide (P := Cycle.Isolated) polynomial_chain Chain.isolation

theorem polynomial_monodromy :
    ComputablePred (fun e => Monodromic (polynomial e)) :=
  Compiled.decide (P := Monodromic) polynomial_chain Chain.monodromy

theorem polynomial_nonisolated :
    DecidesOn (fun e => ¬ Cycle.Isolated (polynomial e)) (fun e => ODE.LS (polynomial e)) :=
  Compiled.nonisolated polynomial_chain Chain.incoming_decision

theorem polynomial_off_monodromy :
    DecidesOn (fun e => ¬ Monodromic (polynomial e)) (fun e => ODE.LS (polynomial e)) ∧
      DecidesOn (fun e => ¬ Monodromic (polynomial e)) (fun e => ODE.LAS (polynomial e)) :=
  Compiled.off_monodromy polynomial_chain Chain.incoming_decision

theorem polynomial_predictions (u : Hilbert16.ODE.Uniform) :
    Guess.Predictions (fun _ => True) polynomial :=
  Compiled.predictions polynomial_chain Chain.incoming_decision (fun e => ⟨degree e,coeff e,.rfl⟩) u

end Plane.Evolution.PolynomialChart.Rational

namespace Plane.AlgebraicSeries
open Chain.Table (Compiled)
open Search

theorem table_nonisolated (d : ℕ) :
    DecidesOn (fun e => ¬ Cycle.Isolated (tableField d e)) (fun e => ODE.LS (tableField d e)) :=
  Compiled.nonisolated (table_chain d) Chain.incoming_decision

theorem table_off_monodromy (d : ℕ) :
    DecidesOn (fun e => ¬ Monodromic (tableField d e)) (fun e => ODE.LS (tableField d e)) ∧
      DecidesOn (fun e => ¬ Monodromic (tableField d e)) (fun e => ODE.LAS (tableField d e)) :=
  Compiled.off_monodromy (table_chain d) Chain.incoming_decision

theorem table_all_bound (u : Hilbert16.ODE.Uniform) (d : ℕ) :
    ∃ B, AllTables d B := by
  obtain ⟨B,hB⟩ := all_bound u d
  exact ⟨B,hB (table_nonisolated d)⟩

end Plane.AlgebraicSeries
