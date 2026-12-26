import Plane.FocalAlgebraicEval
import Plane.FocalAlgebraicGraph

/-! # Effective verification of rational witnesses for algebraic arithmetic -/
noncomputable section
namespace Plane.Focal.Alg
open _root_.Scalar.Numeric

variable {α : Type} [Primcodable α] {a b c t : α → Label} {u v w : α → Poly}

theorem left_pr (ha : Primrec a) : RatName (fun i => left (a i)) :=
  RatName.lit (Primrec.fst.comp (Primrec.snd.comp ha))

theorem right_pr (ha : Primrec a) : RatName (fun i => right (a i)) :=
  RatName.lit (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ha)))

theorem shift_pr (ha : Primrec a) : RatName (fun i => shift (a i)) :=
  RatName.nat (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha)))

theorem good_pr (ha : Primrec a) : PrimrecPred (fun i => Good (a i)) := by
  have hl := left_pr ha
  have hr := right_pr ha
  have hp := Primrec.fst.comp ha
  exact (RatName.zero.lt hl).and ((hl.lt hr).and
    ((RatName.zero.lt (RatName.low' (der_pr.comp hp) hl hr)).and
      (((RatName.eval hp hl).lt RatName.zero).and (RatName.zero.lt (RatName.eval hp hr)))))

theorem negative_pr (ha : Primrec a) (hv : ∀ i, Good (a i)) :
    PrimrecPred (fun i => real (a i) < 0) := by
  have hl := (left_pr ha).lt (shift_pr ha)
  have hr := (shift_pr ha).lt (right_pr ha)
  exact (hr.not.or (hl.and (hr.and (RatName.zero.lt
    (RatName.eval (Primrec.fst.comp ha) (shift_pr ha)))))).of_eq
      fun i => (hv i).negative.symm

theorem positive_pr (ha : Primrec a) (hv : ∀ i, Good (a i)) :
    PrimrecPred (fun i => 0 < real (a i)) := by
  have hl := (left_pr ha).lt (shift_pr ha)
  have hr := (shift_pr ha).lt (right_pr ha)
  exact (hl.not.or (hl.and (hr.and
    ((RatName.eval (Primrec.fst.comp ha) (shift_pr ha)).lt RatName.zero)))).of_eq
      fun i => (hv i).positive.symm

theorem zeroAt_pr {q : α → Poly} {d : α → ℕ} {g : α → ℝ → ℝ}
    (hq : Primrec q) (hw : Primrec w) (hd : Primrec d)
    (hg : RatName (fun i : ℕ × α => g i.2 i.1)) :
    PrimrecPred (fun i => ZeroAt (q i) (w i) (d i) (g i)) := by
  have hi := RatName.nat (Primrec.fst (α := ℕ) (β := α))
  have hh : PrimrecRel (fun n i => g i (n:ℕ) = atR (q i) n * atR (w i) n) :=
    hg.eq ((RatName.eval (hq.comp .snd) hi).mul (RatName.eval (hw.comp .snd) hi))
  have hb := Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp hd (weight_pr.comp hq)) (weight_pr.comp hw))
  apply (hh.forall_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq
  intro i
  simp [ZeroAt]

theorem projects_pr {v : α → Projection} (ha : Primrec a) (ht : Primrec t) (hv : Primrec v) :
    PrimrecPred (fun i => Projects (a i) (t i) (v i)) := by
  have hp := Primrec.fst.comp hv
  have hq := Primrec.fst.comp ha
  unfold Projects Factors Inside
  apply PrimrecPred.and
  · refine zeroAt_pr (Primrec.fst.comp ht) (Primrec.snd.comp hv)
      (Primrec.nat_mul.comp (weight_pr.comp hq) (weight_pr.comp hp)) ?_
    exact RatName.eval (hq.comp .snd)
      (RatName.eval (hp.comp .snd) (RatName.nat .fst))
  · have hl := left_pr ht
    have hr := right_pr ht
    exact ((left_pr ha).lt (RatName.low' hp hl hr)).and
      ((RatName.low' hp hr hl).lt (right_pr ha))

theorem relation_pr (mul : Bool) (ha : Primrec a) (hb : Primrec b) (hc : Primrec c)
    (hu : Primrec u) (hv : Primrec v) (hw : Primrec w) :
    RatName (fun i : ℕ × α =>
      relation mul (a i.2) (b i.2) (c i.2) (u i.2) (v i.2) (w i.2) i.1) := by
  have hi := RatName.nat (Primrec.fst (α := ℕ) (β := α))
  have hx := (RatName.eval (hu.comp .snd) hi).sub (shift_pr (ha.comp .snd))
  have hy := (RatName.eval (hv.comp .snd) hi).sub (shift_pr (hb.comp .snd))
  have hz := (RatName.eval (hw.comp .snd) hi).sub (shift_pr (hc.comp .snd))
  cases mul
  · exact (hx.add hy).sub hz
  · exact (hx.mul hy).sub hz

theorem verifies_pr (mul : Bool) {s : α → Check}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hs : Primrec s) :
    PrimrecPred (fun i => Verifies mul (a i) (b i) (c i) (s i)) := by
  have ht := Primrec.fst.comp hs
  have hu := Primrec.fst.comp (Primrec.snd.comp hs)
  have hv := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have hk := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have hw := Primrec.fst.comp hk
  unfold Verifies
  refine (good_pr ht).and ((projects_pr ha ht hu).and
    ((projects_pr hb ht hv).and ((projects_pr hc ht hw).and ?_)))
  have hd := Primrec.nat_add.comp (Primrec.nat_add.comp
    (weight_pr.comp (Primrec.fst.comp hu)) (weight_pr.comp (Primrec.fst.comp hv)))
    (weight_pr.comp (Primrec.fst.comp hw))
  exact zeroAt_pr (Primrec.fst.comp ht) (Primrec.snd.comp hk) hd
    (relation_pr mul ha hb hc (Primrec.fst.comp hu) (Primrec.fst.comp hv) (Primrec.fst.comp hw))

end Plane.Focal.Alg
