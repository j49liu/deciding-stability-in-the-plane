import Scalar.Hierarchy

/-! Uniform reductions for third-level index sets. -/

namespace Rates
open Scalar

def SigmaThree (p : ℕ → Prop) : Prop :=
  ∃ R : ℕ → Prop, Scalar.PiTwo R ∧ ∀ e, p e ↔ ∃ i, R (Nat.pair e i)

def PiThree (p : ℕ → Prop) : Prop := SigmaThree (fun e => ¬ p e)

theorem finite_columns {p : ℕ → Prop} (hp : PiThree p) :
    ∃ U : ℕ → ℕ → ℕ → Prop,
      (REPred fun z : ℕ × ℕ × ℕ => U z.1 z.2.1 z.2.2) ∧
      ∀ e, p e ↔ ∀ j, Set.Finite {n | U e j n} := by
  obtain ⟨R,hR,h⟩ := hp
  obtain ⟨W,hW,hw⟩ := finite_sections hR
  refine ⟨fun e j => W (Nat.pair e j),?_,?_⟩
  · have hf : Primrec (fun z : ℕ × ℕ × ℕ => (Nat.pair z.1 z.2.1,z.2.2)) :=
      (Primrec₂.natPair.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)
    exact Partrec.comp (show REPred _ from hW) hf.to_comp
  · intro e
    simp only [← hw, ← not_exists, ← h, not_not]

theorem first_entry {A : ℕ → ℕ → Prop} (hA : Scalar.Enumerable A) :
    ∃ U : ℕ → ℕ → ℕ → Prop,
      (PrimrecPred fun z : ℕ × ℕ × ℕ => U z.1 z.2.1 z.2.2) ∧
      (∀ e j, A e j ↔ ∃ n, U e j n) ∧ ∀ e j n m, U e j n → U e j m → n=m := by
  obtain ⟨b,hb,hr⟩ := bounded_matrix (p := fun a : ℕ × ℕ => A a.1 a.2) hA
  refine ⟨fun e j => Machine.First (b (e,j)),?_,?_,fun _ _ _ _ => Machine.first_unique⟩
  · exact Machine.first_primrec.comp (hb.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  · exact fun e j => (hr (e,j)).trans (Machine.halts_iff_first _)


end Rates
