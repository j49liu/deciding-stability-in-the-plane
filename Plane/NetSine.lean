import Plane.NetSineValues

/-!
# A uniform oracle for the two coordinates of a planar sine field

The bound is primitive recursive. Field values are certified by an
enumerable relation that searches for a common Taylor index for the
two coordinates.
-/
noncomputable section
namespace Plane.Euler.Net
open Scalar Numeric Filter

def output (A B : Evaluation) (e d i j : ℕ) : Prop :=
  ∃ n, ready (A (e,i,n)) d ∧ ready (B (e,i,n)) d ∧
    Encodable.encode ((A (e,i,n)).1,(B (e,i,n)).1) = j

theorem output_re {A B : Evaluation} (hA : Primrec A) (hB : Primrec B) :
    REPred (fun z : ℕ × ℕ × ℕ × ℕ => output A B z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let P (z : ℕ × ℕ × ℕ × ℕ) (n : ℕ) :=
    ready (A (z.1,z.2.2.1,n)) z.2.1 ∧ ready (B (z.1,z.2.2.1,n)) z.2.1 ∧
      Encodable.encode ((A (z.1,z.2.2.1,n)).1,(B (z.1,z.2.2.1,n)).1) = z.2.2.2
  have ht : Primrec (fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ => (z.1.1,z.1.2.2.1,z.2)) :=
    (Primrec.fst.comp .fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .fst))).pair .snd)
  have hd : Primrec (fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .fst)
  have hj : Primrec (fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ => z.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  have he := Primrec.encode.comp
    ((Primrec.fst.comp (hA.comp ht)).pair (Primrec.fst.comp (hB.comp ht)))
  have hp : PrimrecRel P := PrimrecPred.and (ready_pr.comp (hA.comp ht) hd)
    (PrimrecPred.and (ready_pr.comp (hB.comp ht) hd) (Primrec.eq.comp he hj))
  exact exists_re (P := P) (PrimrecPred.computablePred hp)

theorem sine_oracle {F : ℕ → Pt → Pt} (h : ∀ i, Sine (fun e z => F e z i)) :
    ∃ o, ∀ e, Accurate o e (F e) := by
  obtain ⟨M,hM,hm⟩ := sine_bound h
  obtain ⟨A,hA⟩ := sine_values (h 0)
  obtain ⟨B,hB⟩ := sine_values (h 1)
  have hb : PrimrecPred (fun z : ℕ × ℕ × ℕ => M (z.1,z.2.1) = z.2.2) :=
    Primrec.eq.comp (hM.comp (Primrec.fst.pair (Primrec.fst.comp .snd)))
      (Primrec.snd.comp .snd)
  let o : Oracle := ⟨fun e R m => M (e,R) = m,output A B,
    hb.computablePred.to_re,output_re hA.prim hB.prim⟩
  refine ⟨o,fun e => ⟨fun R => ⟨_,rfl⟩,?_,?_,?_⟩⟩
  · rintro R _ rfl
    exact hm e R
  · intro d hd i
    obtain ⟨n,ha,hb⟩ :=
      ((ready_eventually hA e i d hd).and (ready_eventually hB e i d hd)).exists
    exact ⟨_,n,ha,hb,rfl⟩
  · rintro d hd i _ ⟨n,ha,hb,rfl⟩
    simp only [norm_point,Pi.sub_apply,pt_zero,pt_one,unpack_encode]
    exact max_le (ready_bound hA ha) (ready_bound hB hb)

theorem sine_routines {F : ℕ → Pt → Pt} (h : ∀ i, Sine (fun e z => F e z i)) :
    ∃ p, ∀ e, Valid grid p e (F e) := by
  obtain ⟨o,ho⟩ := sine_oracle h
  exact ⟨routines o,fun e => valid (ho e)⟩

end Plane.Euler.Net
