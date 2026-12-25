import Plane.Event
import Plane.MeshRE
import Rates.Universal

/-! # One pair of score formulas for all convergent prediction programs -/
namespace Plane.Return.Focus
open Scalar Rates Universal

theorem event_re {p : ℕ → ℕ → Bool} (hp : Computable₂ p) (i : Bool) :
    Enumerable (fun e j => Event (p e) i j) := by
  let A (z : Bool × Bool × ℕ) := z.1 = i ∧ (z.2.2 = 0 ∨ z.2.1 ≠ z.1)
  have ha : PrimrecPred A := (Primrec.eq.comp .fst (.const i)).and
    ((Primrec.eq.comp (Primrec.snd.comp .snd) (.const 0)).or
      (Primrec.eq.comp (Primrec.fst.comp .snd) .fst).not)
  have hb : Computable (fun z : ℕ × ℕ => (p z.1 z.2,p z.1 (z.2-1),z.2)) :=
    (hp.comp .fst .snd).pair ((hp.comp .fst (Primrec.nat_sub.comp .snd (.const 1)).to_comp).pair .snd)
  exact Partrec.comp ha.computablePred.to_re hb

def Record (i : Bool) (e j : ℕ) : Prop :=
  U (if i then e.unpair.1 else e.unpair.2) j

theorem record_re (i : Bool) : Enumerable (Record i) := by
  have h : REPred (fun z : ℕ × ℕ => U z.1 z.2) := enumerable
  have hk : Primrec (fun z : ℕ × ℕ => (if i then z.1.unpair.1 else z.1.unpair.2,z.2)) := by
    cases i
    · exact (Primrec.snd.comp (Primrec.unpair.comp .fst)).pair .snd
    · exact (Primrec.fst.comp (Primrec.unpair.comp .fst)).pair .snd
  have ht := Euler.pre h hk
  exact ht

theorem compile {p : ℕ → ℕ → Bool} (hp : Computable₂ p) :
    ∃ k : ℕ → ℕ, Primrec k ∧ ∀ e i j, Event (p e) i j ↔ Record i (k e) j := by
  obtain ⟨a,ha,h₁⟩ := universal (event_re hp true)
  obtain ⟨b,hb,h₂⟩ := universal (event_re hp false)
  refine ⟨fun e => Nat.pair (a e) (b e),Primrec₂.natPair.comp ha hb,fun e i j => ?_⟩
  cases i
  · simpa [Record] using h₂ e j
  · simpa [Record] using h₁ e j

structure UniversalScores (S H : ℕ → Bool → ℝ → ℝ) : Prop where
  marker : ∀ i, Sine (fun e (z : Fin 2 → ℝ) => S e i (z 0))
  penalty : ∀ i, Sine (fun e (z : Fin 2 → ℝ) => H e i (z 0))
  nonneg : ∀ e i x, 0 ≤ S e i x ∧ 0 ≤ H e i x
  represents : ∀ (p : ℕ → ℕ → Bool), Computable₂ p → ∃ k : ℕ → ℕ, Primrec k ∧
    ∀ e, Scores (p e) (S (k e)) (H (k e))

theorem universal_scores : ∃ S H, UniversalScores S H := by
  choose S H hs hh hn hr hw using fun i => one_bit (record_re i)
  refine ⟨fun e i => S i e,fun e i => H i e,hs,hh,fun e i => hn i e,fun p hp => ?_⟩
  obtain ⟨k,hk,he⟩ := compile hp
  refine ⟨k,hk,fun e => ⟨fun i => hn i (k e),fun i => ?_,fun i x hx => ?_,fun i j hj => ?_⟩⟩
  · have hc := continuous_eval (hs i) (k e)
    have hd : Continuous (fun x => 1 + S i (k e) x) := continuous_const.add hc
    exact (hc.div hd (fun x => (add_pos_of_pos_of_nonneg zero_lt_one (hn i (k e) x).1).ne')).sub
      (continuous_eval (hh i) (k e))
  · obtain ⟨j,hj,hj'⟩ := hr i _ x hx
    exact ⟨j,(he e i j).mpr hj,hj'⟩
  · exact hw i _ j ((he e i j).mp hj)

end Plane.Return.Focus
