import Plane.Search
import Plane.GermPredictor

/-! # Computing the limit of a prediction on a promise domain

`Scalar.Machine.Predicate` is universal halting on a pair of program and
input codes. A change after a specified prediction stage is enumerable.
A halting query therefore determines whether the prediction is final.
-/

noncomputable section
namespace Plane.Search
open Rates Scalar Classical Filter

/-- Each query returns the input index and a halting bit. This supplies a
promised input to `Rates.Algorithm` without requiring any enumeration or
decision procedure for the promise itself. -/
def given (D : ℕ → Prop) (i : {e // D e}) (n : ℕ) : ℕ :=
  Nat.pair i.val (bit Machine.Predicate n)

/-- One algorithm must halt and return the answer for every input in D.
Outside D the prediction need not converge and no termination is required. -/
def HaltOn (D P : ℕ → Prop) : Prop :=
  Algorithm (given D) (fun i (_ : Unit) => bit P i.val)

variable {D P : ℕ → Prop}

/-- Composing with any computable family of promised inputs recovers an
ordinary oracle algorithm whose only oracle is universal halting. -/
theorem HaltOn.pullback (h : HaltOn D P) {f : ℕ → ℕ} (hf : Computable f)
    (hd : ∀ n, D (f n)) : Relative (fun n => P (f n)) Machine.Predicate := by
  let s (_ : Unit) (n : ℕ) : {e // D e} := ⟨f n, hd n⟩
  have ho : Algorithm (fun _ : Unit => bit Machine.Predicate)
      (fun j (x : ℕ × ℕ) => given D (s j x.1) x.2) :=
    (((Algorithm.base hf).comp .fst).pair (Algorithm.query.comp .snd)).map Primrec₂.natPair
  exact (Algorithm.parameter h s ho).comp (Algorithm.id.pair (.const ()))

theorem HaltOn.relative (h : HaltOn (fun _ => True) P) : Relative P Machine.Predicate :=
  h.pullback Computable.id (fun _ => trivial)

private theorem input {α : Type} [Primcodable α] :
    Algorithm (given D) (fun i (_ : α) => i.val) := by
  apply (((Algorithm.query (O := given D)).comp (.const 0)).map
    (Primrec.fst.comp Primrec.unpair)).of_eq
  intro i x
  simp [given]

private theorem is_final {R : ℕ × ℕ → Prop} (hr : REPred R) :
    Algorithm (given D) (fun i (x : Unit × ℕ) =>
      @decide (¬ R (i.val, x.2)) (Classical.propDecidable _)) := by
  obtain ⟨b,hb,he⟩ := bounded_matrix hr
  have post : Primrec (fun n : ℕ => decide (¬ n.unpair.2 = 1)) :=
    (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (.const 1)).not.decide
  apply (((Algorithm.query (O := given D)).comp
    ((input.pair .snd).map hb)).map post).of_eq
  intro i x
  simp [given,bit_one,he]

theorem halt_of_limit {T : ℕ → ℕ → Bool} (hT : Computable₂ T)
    (h : ∀ i, D i → ∀ᶠ n in atTop, T i n = true ↔ P i) : HaltOn D P := by
  let change (x : ℕ × ℕ) := ∃ m, T x.1 (x.2 + m) ≠ T x.1 x.2
  have hr : REPred change := by
    apply exists_re (P := fun (x : ℕ × ℕ) m => T x.1 (x.2+m) ≠ T x.1 x.2)
    apply ComputablePred.not
    exact Computable.computablePred (Primrec.eq.decide.to_comp.comp
      (hT.comp (Computable.fst.comp .fst)
        (Primrec.nat_add.to_comp.comp (Computable.snd.comp .fst) .snd))
      (hT.comp (Computable.fst.comp .fst) (Computable.snd.comp .fst)))
  have done (i : {e // D e}) (_ : Unit) : ∃ n, ¬ change (i.val,n) := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp (h i.val i.property)
    refine ⟨n,?_⟩
    rintro ⟨m,hm⟩
    exact hm (Bool.eq_iff_iff.mpr ((hn _ (Nat.le_add_right n m)).trans (hn n le_rfl).symm))
  obtain ⟨k,hk,hfinal⟩ := Algorithm.find
    (R := fun (i : {e // D e}) (_ : Unit) n => ¬ change (i.val,n)) (is_final hr) done
  have hbit : Primrec (fun b : Bool => if b = true then (1 : ℕ) else 0) :=
    Primrec.ite (Primrec.eq.comp .id (.const true)) (.const _) (.const _)
  apply (((Algorithm.base hT).comp (input.pair hk)).map hbit).of_eq
  intro i u
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h i.val i.property)
  have hx : T i.val (k i u + N) = T i.val (k i u) :=
    of_not_not (fun hn => hfinal i u ⟨N,hn⟩)
  have hf := hN _ (Nat.le_add_left N (k i u))
  rw [hx] at hf
  simp [bit,hf]

end Plane.Search

namespace Plane.AlgebraicSeries.Guess
variable {D P : ℕ → Prop} {V : ℕ → ℂ → ℂ}

theorem Test.halt (h : Test D P) : Search.HaltOn D P := by
  obtain ⟨T,hT,ht⟩ := h
  exact Search.halt_of_limit hT.to_comp ht

theorem Predictions.halt (h : Predictions D V) :
    Search.HaltOn D (fun i => ODE.LS (V i)) ∧ Search.HaltOn D (fun i => ODE.LAS (V i)) := by
  obtain ⟨G,hG,hg⟩ := h
  exact ⟨Test.halt ⟨fun i n => (G i n).1,Primrec.fst.comp hG,fun i hi =>
    (hg i hi).mono fun _ ha => ha.1⟩,
    Test.halt ⟨fun i n => (G i n).2,Primrec.snd.comp hG,fun i hi =>
    (hg i hi).mono fun _ ha => ha.2⟩⟩

end Plane.AlgebraicSeries.Guess
