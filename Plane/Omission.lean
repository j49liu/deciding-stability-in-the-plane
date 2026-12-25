import Plane.Index

/-!
# Reducing totality to at most one omitted label

A failure at input n affects exactly one label, which records the first stage
at which all previous inputs had succeeded. This transformation is uniform
in a binary c.e. relation, so it can also be used in each column separately.
-/

namespace Plane.Index
open Scalar Rates Rates.Universal

theorem section_prefix {R : ℕ → ℕ → Prop} (hr : Enumerable R) :
    Enumerable fun e n => ∀ i < n, R e i := by
  obtain ⟨b,hb,he⟩ := bounded_matrix (p := fun z : ℕ × ℕ => R z.1 z.2) hr
  let A (i : ℕ) (p : ℕ × ℕ) := Machine.BoundedTrace (b (p.1,i)) p.2
  have ha : PrimrecRel A := Machine.boundedTrace_primrecRel.comp
    (hb.comp ((Primrec.fst.comp .snd).pair .fst)) (Primrec.snd.comp .snd)
  let W (p : ℕ × ℕ) (s : ℕ) := ∀ i < p.2, A i (p.1,s)
  have hw : PrimrecRel W := by
    apply (ha.forall_mem_list.comp (Primrec.list_range.comp (Primrec.snd.comp .fst))
      ((Primrec.fst.comp .fst).pair .snd)).of_eq
    simp [W]
  apply (exists_re (P := W) (PrimrecPred.computablePred hw)).of_eq
  intro p
  constructor
  · rintro ⟨s,hs⟩ i hi
    exact (he (p.1,i)).mpr (Machine.boundedTrace_sound (hs i hi))
  · intro h
    have ht : ∀ i < p.2, ∃ s, A i (p.1,s) :=
      fun i hi => (Machine.predicate_iff_exists_bound _).mp ((he (p.1,i)).mp (h i hi))
    choose! t ht' using ht
    obtain ⟨s,hs⟩ := ((Set.finite_Iio p.2).image t).bddAbove
    exact ⟨s,fun i hi => Machine.boundedTrace_mono (hs ⟨i,hi,rfl⟩) (ht' i hi)⟩

theorem omit_one {R : ℕ → ℕ → Prop} (hr : Enumerable R) :
    ∃ S, Enumerable S ∧ (∀ e, (∀ n, R e n) ↔ ∀ n, S e n) ∧
      ∀ e, Set.Subsingleton {n | ¬ S e n} := by
  obtain ⟨A,hA,hpre,hu⟩ := first_entry (section_prefix hr)
  obtain ⟨b,hb,he⟩ := bounded_matrix (p := fun z : ℕ × ℕ => R z.1 z.2) hr
  let S (e x : ℕ) := ¬ A e x.unpair.1 x.unpair.2 ∨ R e x.unpair.1
  refine ⟨S,?_,?_,?_⟩
  · let T (p : ℕ × ℕ) (s : ℕ) := ¬ A p.1 p.2.unpair.1 p.2.unpair.2 ∨
      Machine.BoundedTrace (b (p.1,p.2.unpair.1)) s
    have hT : PrimrecRel T := by
      have ha := hA.comp (Primrec.fst.pair (Primrec.unpair.comp .snd))
      exact PrimrecPred.or (ha.not.comp .fst) (Machine.boundedTrace_primrecRel.comp
        (hb.comp ((Primrec.fst.comp .fst).pair
          ((Primrec.fst.comp Primrec.unpair).comp (Primrec.snd.comp .fst)))) .snd)
    apply (exists_re (P := T) (PrimrecPred.computablePred hT)).of_eq
    intro p
    have eq := (he (p.1,p.2.unpair.1)).trans (Machine.predicate_iff_exists_bound _)
    simp only [T,S,exists_or]
    dsimp at eq
    rw [eq]
    simp
  · intro e
    refine ⟨fun h x => Or.inr (h _),fun h n => ?_⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain ⟨s,hs⟩ := (hpre e n).mp ih
      simpa [S,hs] using h (Nat.pair n s)
  · intro e
    have aux (x : ℕ) (hx : ¬ S e x) :
        A e x.unpair.1 x.unpair.2 ∧ ¬ R e x.unpair.1 := by
      simpa [S] using hx
    intro x hx y hy
    obtain ⟨ax,nx⟩ := aux x hx
    obtain ⟨ay,ny⟩ := aux y hy
    have hxy := (hpre _ _).mpr ⟨_,ax⟩
    have hyx := (hpre _ _).mpr ⟨_,ay⟩
    have heq : x.unpair.1 = y.unpair.1 := le_antisymm
      (le_of_not_gt fun h => ny (hxy _ h)) (le_of_not_gt fun h => nx (hyx _ h))
    rw [heq] at ax
    have heq2 := hu _ _ _ _ ax ay
    exact (Nat.pair_unpair x).symm.trans ((congrArg₂ Nat.pair heq heq2).trans (Nat.pair_unpair y))

theorem total_single_omission :
    ∃ f : ℕ → ℕ, Primrec f ∧ (∀ e, Total e ↔ Total (f e)) ∧
      ∀ e, Set.Subsingleton {n | ¬ U (f e) n} := by
  obtain ⟨S,hS,ht,hs⟩ := omit_one enumerable
  obtain ⟨f,hf,he⟩ := universal hS
  refine ⟨f,hf,fun e => by simpa only [Total,he] using ht e,fun e => ?_⟩
  simpa only [he] using hs e

end Plane.Index
