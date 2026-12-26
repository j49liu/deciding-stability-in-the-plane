import Plane.Search
import Plane.Upper

/-! # Center oracle reductions on a promise domain -/
namespace Plane.Search
open Rates Classical

/-- The queries are fixed before receiving either answer. On a promised input
both queries are promised, and the partial recursive postprocessor halts on
the two correct answers. Using `s = id` needs only one distinct query. -/
def TwoQueryOn (D P Q : ℕ → Prop) : Prop :=
  ∃ (s : ℕ → ℕ) (post : ℕ × ℕ × ℕ → Part ℕ), Computable s ∧
    (∀ i, D i → D (s i)) ∧ Partrec post ∧
    ∀ i, D i → bit P i ∈ post (i, bit Q i, bit Q (s i))

def CenterReductions (D L B C : ℕ → Prop) : Prop :=
  TwoQueryOn D C B ∧ TwoQueryOn D C L ∧ TwoQueryOn D B C ∧ TwoQueryOn D L C

theorem center_reductions {D L B C : ℕ → Prop} {s : ℕ → ℕ}
    (hl : Upper REPred D (fun i => ¬ L i)) (hb : Upper REPred D B)
    (hs : Computable s) (hv : ∀ i, D i → D (s i))
    (hbl : ∀ i, D i → B i → L i) (hc : ∀ i, D i → (C i ↔ L i ∧ ¬ B i))
    (hlc : ∀ i, D i → (C i ↔ L i ∧ L (s i)))
    (hcb : ∀ i, D i → (C i ↔ ¬ B i ∧ ¬ B (s i))) : CenterReductions D L B C := by
  obtain ⟨Y,hy,hey⟩ := hl
  obtain ⟨X,hx,hex⟩ := hb
  have eqv (i) (hi : D i) (hn : ¬ C i) : B i ↔ L i :=
    ⟨hbl i hi, fun hu => by_contra fun h => hn ((hc i hi).mpr ⟨hu,h⟩)⟩
  have hd : DecidesOn (fun i => D i ∧ ¬ C i) B :=
    race hx hy fun i hi =>
      ⟨hex i hi.1, (hey i hi.1).trans (not_congr (eqv i hi.1 hi.2).symm)⟩
  obtain ⟨k,hk,hpost⟩ := hd
  have hp : ComputablePred (fun x : ℕ × ℕ × ℕ => x.2.1 = 1) :=
    PrimrecPred.computablePred (Primrec.eq.comp (Primrec.fst.comp .snd) (.const 1))
  refine ⟨?_,?_,?_,?_⟩
  · have hq : Primrec (fun x : ℕ × ℕ × ℕ => (1 - x.2.1) * (1 - x.2.2)) :=
      Primrec.nat_mul.comp (Primrec.nat_sub.comp (.const 1) (Primrec.fst.comp .snd))
        (Primrec.nat_sub.comp (.const 1) (Primrec.snd.comp .snd))
    refine ⟨s,_,hs,hv,hq.to_comp.partrec,fun i hi => ?_⟩
    by_cases ha : B i <;> by_cases hb : B (s i) <;> simp [bit,hcb i hi,ha,hb]
  · have hq : Primrec (fun x : ℕ × ℕ × ℕ => x.2.1 * x.2.2) :=
      Primrec.nat_mul.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
    refine ⟨s,_,hs,hv,hq.to_comp.partrec,fun i hi => ?_⟩
    by_cases ha : L i <;> by_cases hb : L (s i) <;> simp [bit,hlc i hi,ha,hb]
  · refine ⟨id,_,Computable.id,fun _ h => h,
      Partrec.cond hp.decide (Computable.const (0:ℕ)).partrec (hk.comp Computable.fst),
      fun i hi => ?_⟩
    by_cases h : C i
    · simp [bit,h,((hc i hi).mp h).2]
    · simpa [bit,h] using hpost i ⟨hi,h⟩
  · refine ⟨id,_,Computable.id,fun _ h => h,
      Partrec.cond hp.decide (Computable.const (1:ℕ)).partrec (hk.comp Computable.fst),
      fun i hi => ?_⟩
    by_cases h : C i
    · simp [bit,h,((hc i hi).mp h).1]
    · simpa [bit,h,eqv i hi h] using hpost i ⟨hi,h⟩

variable {D P Q L B C : ℕ → Prop}

/-- A decision procedure on the oracle's promise suffices to answer all
queries made on a promised input. -/
theorem TwoQueryOn.decides (h : TwoQueryOn D P Q) (hq : DecidesOn D Q) :
    DecidesOn D P := by
  obtain ⟨s,p,hs,hv,hp,he⟩ := h
  obtain ⟨q,hq,hq'⟩ := hq
  have hk : Partrec (fun u : (ℕ × ℕ) × ℕ => p (u.1.1,u.1.2,u.2)) :=
    hp.comp ((Computable.fst.comp .fst).pair ((Computable.snd.comp .fst).pair .snd))
  refine ⟨_,hq.bind (((hq.comp hs).comp Computable.fst).bind hk.to₂).to₂,fun i hi => ?_⟩
  exact Part.mem_bind_iff.mpr ⟨_,hq' i hi,
    Part.mem_bind_iff.mpr ⟨_,hq' _ (hv i hi),he i hi⟩⟩

/-- On a total domain this is an oracle algorithm in the sense of `Rates`. -/
theorem TwoQueryOn.relative (h : TwoQueryOn (fun _ => True) P Q) : Relative P Q := by
  obtain ⟨s,p,hs,_,hp,he⟩ := h
  have ha : Algorithm (fun _ : Unit => bit Q) (fun _ i => (i,bit Q i,bit Q (s i))) :=
    Algorithm.id.pair (Algorithm.query.pair (Algorithm.query.comp (.base hs)))
  exact ha.finish hp fun _ i => he i trivial

theorem CenterReductions.decides (h : CenterReductions D L B C) :
    (DecidesOn D C ↔ DecidesOn D B) ∧ (DecidesOn D C ↔ DecidesOn D L) :=
  ⟨⟨h.2.2.1.decides,h.1.decides⟩,⟨h.2.2.2.decides,h.2.1.decides⟩⟩

end Plane.Search
