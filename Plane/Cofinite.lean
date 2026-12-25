import Plane.Omission

/-! # Cofiniteness and the third level of the arithmetical hierarchy -/

namespace Plane.Index
open Scalar Rates Rates.Universal

/-- A finite disjunction of totality tests is again a totality test.
The disjunct witnessing success may initially depend on the tested length. -/
theorem finite_disjunction {P : ℕ → Prop} (hp : PiTwo P) :
    PiTwo fun z => ∃ i ≤ z.unpair.2, P (Nat.pair z.unpair.1 i) := by
  obtain ⟨R,hR,h⟩ := all_of_pi hp
  let T (p : ℕ × ℕ) (i : ℕ) := i ≤ p.1.unpair.2 ∧
    ∀ j < p.2, R (Nat.pair p.1.unpair.1 i) j
  have hT : REPred (fun a : (ℕ × ℕ) × ℕ => T a.1 a.2) := by
    obtain ⟨b,hb,he⟩ := bounded_matrix (p := fun p : ℕ × ℕ => ∀ j < p.2, R p.1 j)
      (section_prefix hR)
    let W (a : (ℕ × ℕ) × ℕ) (s : ℕ) := a.2 ≤ a.1.1.unpair.2 ∧
      Machine.BoundedTrace (b (Nat.pair a.1.1.unpair.1 a.2,a.1.2)) s
    have hw : PrimrecRel W := by
      have hz : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.1.1.unpair) :=
        Primrec.unpair.comp (Primrec.fst.comp (Primrec.fst.comp .fst))
      have hi : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.2) := Primrec.snd.comp .fst
      exact PrimrecPred.and (Primrec.nat_le.comp hi (Primrec.snd.comp hz))
        (Machine.boundedTrace_primrecRel.comp
          (hb.comp ((Primrec₂.natPair.comp (Primrec.fst.comp hz) hi).pair
            (Primrec.snd.comp (Primrec.fst.comp .fst)))) .snd)
    apply (exists_re (P := W) (PrimrecPred.computablePred hw)).of_eq
    intro a
    have heq := (he (Nat.pair a.1.1.unpair.1 a.2,a.1.2)).trans
      (Machine.predicate_iff_exists_bound _)
    dsimp at heq
    exact exists_and_left.trans (and_congr_right fun _ => heq.symm)
  have hh : Enumerable (fun z n => ∃ i, T (z,n) i) := project_enumerable (P := T) hT
  refine ⟨_,hh,fun z => ?_⟩
  change (¬ ∃ i ≤ z.unpair.2, P (Nat.pair z.unpair.1 i)) ↔
    ∃ n, ¬ ∃ i, T (z,n) i
  simp only [h,T]
  constructor
  · intro hn
    push Not at hn
    choose! j hj using hn
    obtain ⟨m,hm⟩ := ((Set.finite_Iic z.unpair.2).image j).bddAbove
    refine ⟨m+1,?_⟩
    rintro ⟨i,hi,hs⟩
    exact hj i hi (hs _ (Nat.lt_succ_of_le (hm ⟨_,hi,rfl⟩)))
  · rintro ⟨n,hn⟩ ⟨i,hi,hall⟩
    exact hn ⟨i,hi,fun j _ => hall j⟩

def Cofinite (e : ℕ) := Set.Finite {n | ¬ U e n}

theorem cofinite_upper : SigmaThree Cofinite := by
  let R (z k : ℕ) := U z.unpair.1 (z.unpair.2 + 1 + k)
  have hR : Enumerable R := by
    have hz : Primrec (fun a : ℕ × ℕ => a.1.unpair) := Primrec.unpair.comp .fst
    have hf : Primrec (fun a : ℕ × ℕ => (a.1.unpair.1, a.1.unpair.2 + 1 + a.2)) :=
      (Primrec.fst.comp hz).pair
        (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp hz)) .snd)
    have hu : REPred (fun z : ℕ × ℕ => U z.1 z.2) := enumerable
    have hh := Partrec.comp hu hf.to_comp
    exact hh
  refine ⟨_,pi_all hR,fun e => ?_⟩
  simp only [R,Nat.unpair_pair]
  constructor
  · intro h
    obtain ⟨m,hm⟩ := Set.Finite.bddAbove h
    refine ⟨m, fun k => Classical.byContradiction fun hn => ?_⟩
    have : m+1+k ≤ m := hm hn
    omega
  · rintro ⟨m,hm⟩
    apply (Set.finite_Iic m).subset
    intro n hn
    by_contra h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n from Nat.lt_of_not_ge h)
    exact hn (hm k)

theorem cofinite_complete : Complete SigmaThree Cofinite := by
  refine ⟨cofinite_upper,?_⟩
  rintro p ⟨Q,hQ,hp⟩
  obtain ⟨R,hR,h⟩ := all_of_pi (finite_disjunction hQ)
  obtain ⟨S,hS,he,hs⟩ := omit_one hR
  let A (e n : ℕ) := S (Nat.pair e n.unpair.1) n.unpair.2
  have hA : Enumerable A := by
    have hn : Primrec (fun a : ℕ × ℕ => a.2.unpair) := Primrec.unpair.comp .snd
    exact Partrec.comp (show REPred _ from hS)
      ((Primrec₂.natPair.comp .fst (Primrec.fst.comp hn)).pair (Primrec.snd.comp hn)).to_comp
  obtain ⟨f,hf,ha⟩ := universal hA
  refine ⟨f,hf.to_comp,fun e => ?_⟩
  have hh (j : ℕ) : (∃ i ≤ j, Q (Nat.pair e i)) ↔ ∀ n, S (Nat.pair e j) n := by
    simpa only [Nat.unpair_pair] using (h (Nat.pair e j)).trans (he _)
  rw [hp,Cofinite]
  simp only [← ha,A]
  constructor
  · rintro ⟨i,hi⟩
    have hfin := (Set.finite_Iio i).biUnion (fun j _ =>
      (hs (Nat.pair e j)).finite.image (Nat.pair j))
    apply hfin.subset
    intro n hn
    have hj : n.unpair.1 < i :=
      lt_of_not_ge fun hle => hn ((hh _).mp ⟨_,hle,hi⟩ _)
    exact Set.mem_iUnion₂.mpr ⟨_,hj,_,hn,Nat.pair_unpair n⟩
  · intro hfin
    obtain ⟨M,hM⟩ := (hfin.image (fun n => n.unpair.1)).bddAbove
    have hall : ∀ n, S (Nat.pair e (M+1)) n := by
      intro n
      by_contra hn
      have : M+1 ≤ M := hM ⟨Nat.pair (M+1) n, by simpa using hn, by simp⟩
      omega
    obtain ⟨i,_,hi⟩ := (hh _).mpr hall
    exact ⟨i,hi⟩

theorem coinfinite_complete : Complete PiThree (fun e => ¬Cofinite e) := by
  refine ⟨by simpa [PiThree] using cofinite_upper, fun p hp => ?_⟩
  obtain ⟨f,hf,he⟩ := cofinite_complete.2 (fun e => ¬p e) hp
  exact ⟨f,hf,fun e => by simpa using not_congr (he e)⟩

end Plane.Index
