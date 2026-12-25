import Plane.MeshTests

/-!
# Enumerating finite mesh certificates

A certificate may use finite lists of arbitrary lengths. We enumerate
their codes together with the integer parameters. A single time bound
for all the positive tests on a finite list suffices. No termination
assumption on a failed test enters the construction.
-/

namespace Plane.Euler
open Scalar Machine Denumerable Encodable

variable {α β : Type} [Primcodable α]

theorem pre [Primcodable β] {P : β → Prop} {f : α → β}
    (hp : REPred P) (hf : Primrec f) : REPred (fun x => P (f x)) :=
  Partrec.comp hp hf.to_comp

theorem both {P Q : α → Prop} (hp : REPred P) (hq : REPred Q) :
    REPred (fun x => P x ∧ Q x) := by
  obtain ⟨a,ha,ha'⟩ := bounded_matrix hp
  obtain ⟨b,hb,hb'⟩ := bounded_matrix hq
  let T (x : α) (n : ℕ) := BoundedTrace (a x) n ∧ BoundedTrace (b x) n
  have ht : PrimrecRel T := PrimrecPred.and
    (boundedTrace_primrecRel.comp (ha.comp .fst) .snd)
    (boundedTrace_primrecRel.comp (hb.comp .fst) .snd)
  apply (exists_re (P := T) (PrimrecPred.computablePred ht)).of_eq
  intro x
  rw [ha' x,hb' x]
  constructor
  · rintro ⟨n,hn,hm⟩
    exact ⟨boundedTrace_sound hn,boundedTrace_sound hm⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨m,hm⟩ := (predicate_iff_exists_bound _).mp h₁
    obtain ⟨n,hn⟩ := (predicate_iff_exists_bound _).mp h₂
    exact ⟨max m n,boundedTrace_mono (le_max_left ..) hm,boundedTrace_mono (le_max_right ..) hn⟩

theorem enum_exists [Denumerable β] {P : α → β → Prop}
    (h : REPred (fun y : α × β => P y.1 y.2)) :
    REPred (fun x => ∃ b, P x b) := by
  apply (Index.project_enumerable (P := fun x n => P x (ofNat β n))
    (pre h (Primrec.fst.pair ((Primrec.ofNat β).comp .snd)))).of_eq
  intro x
  exact ⟨fun ⟨n,hn⟩ => ⟨_,hn⟩,fun ⟨b,hb⟩ => ⟨encode b,by simpa using hb⟩⟩

theorem enum_all {N : α → ℕ} {P : α → ℕ → Prop} (hn : Primrec N)
    (h : REPred (fun y : α × ℕ => P y.1 y.2)) :
    REPred (fun x => ∀ i < N x, P x i) := by
  obtain ⟨b,hb,he⟩ := bounded_matrix h
  let A (i : ℕ) (p : α × ℕ) := BoundedTrace (b (p.1,i)) p.2
  have ha : PrimrecRel A := boundedTrace_primrecRel.comp
    (hb.comp ((Primrec.fst.comp .snd).pair .fst)) (Primrec.snd.comp .snd)
  let W (x : α) (s : ℕ) := ∀ i < N x, A i (x,s)
  have hw : PrimrecRel W := by
    apply (ha.forall_mem_list.comp (Primrec.list_range.comp (hn.comp .fst))
      (Primrec.fst.pair .snd)).of_eq
    simp [W]
  apply (exists_re (P := W) (PrimrecPred.computablePred hw)).of_eq
  intro x
  constructor
  · rintro ⟨s,hs⟩ i hi
    exact (he (x,i)).mpr (boundedTrace_sound (hs i hi))
  · intro hh
    have ht : ∀ i < N x, ∃ s, A i (x,s) :=
      fun i hi => (predicate_iff_exists_bound _).mp ((he (x,i)).mp (hh i hi))
    choose! t ht' using ht
    obtain ⟨s,hs⟩ := ((Set.finite_Iio (N x)).image t).bddAbove
    exact ⟨s,fun i hi => boundedTrace_mono (hs ⟨i,hi,rfl⟩) (ht' i hi)⟩

theorem B_primrec : Primrec₂ B := by
  have hp : Primrec (fun n : ℕ => 3^n) := by
    rw [Primrec.nat_iff]
    simpa [Nat.unpaired] using Nat.Primrec.pow.comp ((Nat.Primrec.const 3).pair Nat.Primrec.id)
  change Primrec (fun p : ℕ × ℕ => B p.1 p.2)
  simp only [B,sq]
  exact Primrec.nat_mul.comp (hp.comp (Primrec.nat_mul.comp .fst .snd))
    (Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp .snd
      (Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp .fst .fst))))

variable {E : Type} [NormedAddCommGroup E] (g : Grid E) (p : Routines)

private theorem inside_re {i R : α → ℕ} (hi : Primrec i) (hR : Primrec R) :
    REPred (fun x => ‖g.pt (i x)‖ < R x) := by
  apply (pre g.near (hi.pair (hR.pair (.const (1,0,1))))).of_eq
  intro x
  simp

theorem trial_re {e R d L i k : α → ℕ} (he : Primrec e) (hR : Primrec R)
    (hd : Primrec d) (hL : Primrec L) (hi : Primrec i) (hk : Primrec k) :
    REPred (fun x => Trial g p (e x) (R x) (d x) (L x) (i x) (k x)) := by
  unfold Trial
  apply enum_exists
  simp only [← List.getD_eq_getElem?_getD]
  have hxs : Primrec (fun y : α × List ℕ => y.2) := .snd
  have hv : Primrec (fun y : (α × List ℕ) × ℕ => y.1.2.getD y.2 0) :=
    (Primrec.list_getD 0).comp (hxs.comp .fst) .snd
  have hw : Primrec (fun y : (α × List ℕ) × ℕ => y.1.2.getD (y.2+1) 0) :=
    (Primrec.list_getD 0).comp (hxs.comp .fst) (Primrec.succ.comp .snd)
  refine both (Primrec.eq.comp ((Primrec.list_getD 0).comp hxs (.const 0))
    (hi.comp .fst)).computablePred.to_re ?_
  refine both (Primrec.eq.comp ((Primrec.list_getD 0).comp hxs (hL.comp .fst))
    (hk.comp .fst)).computablePred.to_re ?_
  refine both (enum_all (hL.comp .fst) ?_) (enum_all (Primrec.succ.comp (hL.comp .fst)) ?_)
  · exact pre p.step_re ((he.comp (Primrec.fst.comp .fst)).pair
      ((hd.comp (Primrec.fst.comp .fst)).pair (hv.pair hw)))
  · exact inside_re g hv (hR.comp (Primrec.fst.comp .fst))


theorem conditions {e R M d t : α → ℕ} {P : α → Prop}
    (he : Primrec e) (hR : Primrec R) (hM : Primrec M) (hd : Primrec d) (ht : Primrec t)
    (h : REPred P) :
    REPred (fun x => p.bound (e x) (R x) (M x) ∧ 0 < d x ∧ 4*M x ≤ d x ∧
      4*B (M x) (t x) ≤ d x ∧ P x) := by
  refine both (pre p.bound_re (he.pair (hR.pair hM))) ?_
  refine both (Primrec.nat_lt.comp (.const 0) hd).computablePred.to_re ?_
  refine both (Primrec.nat_le.comp (Primrec.nat_mul.comp (.const 4) hM) hd).computablePred.to_re ?_
  exact both (Primrec.nat_le.comp
    (Primrec.nat_mul.comp (.const 4) (B_primrec.comp hM ht)) hd).computablePred.to_re h

private theorem each_re {e R d M a b m t : α → ℕ}
    (he : Primrec e) (hR : Primrec R) (hd : Primrec d) (hM : Primrec M)
    (ha : Primrec a) (hb : Primrec b) (hm : Primrec m) (ht : Primrec t) :
    REPred (fun x => ∀ j < g.count (a x) (b x) (d x), ∃ k,
      Trial g p (e x) (R x) (d x) (t x*d x) (g.net (a x) (b x) (d x) j) k ∧
      ‖g.pt k‖ + (B (M x) (t x):ℝ)/(d x) < (1:ℝ)/((m x)+1)) := by
  apply enum_all (g.count_pr.comp (ha.pair (hb.pair hd)))
  apply Index.project_enumerable
  have hx : Primrec (fun y : (α × ℕ) × ℕ => y.1.1) := Primrec.fst.comp .fst
  have hj := Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have hn := g.net_pr.comp ((ha.comp hx).pair ((hb.comp hx).pair ((hd.comp hx).pair hj)))
  refine both (trial_re g p (he.comp hx) (hR.comp hx) (hd.comp hx)
    ((Primrec.nat_mul.comp ht hd).comp hx) hn .snd) ?_
  apply (pre g.near (Primrec.snd.pair ((Primrec.const 1).pair
    ((Primrec.succ.comp (hm.comp hx)).pair (((B_primrec.comp hM ht).comp hx).pair
      (hd.comp hx)))))).of_eq
  intro y
  simp

theorem entry_re {e a b m t : α → ℕ} (he : Primrec e) (ha : Primrec a)
    (hb : Primrec b) (hm : Primrec m) (ht : Primrec t) :
    REPred (fun x => Entry g p (e x) (a x) (b x) (m x) (t x)) := by
  unfold Entry
  apply (enum_exists (P := fun x (y : ℕ × ℕ × ℕ) =>
    p.bound (e x) y.1 y.2.1 ∧ 0 < y.2.2 ∧ 4*y.2.1 ≤ y.2.2 ∧
    4*B y.2.1 (t x) ≤ y.2.2 ∧
    ∀ j < g.count (a x) (b x) y.2.2, ∃ k,
      Trial g p (e x) y.1 y.2.2 (t x*y.2.2) (g.net (a x) (b x) y.2.2 j) k ∧
      ‖g.pt k‖ + (B y.2.1 (t x):ℝ)/y.2.2 < (1:ℝ)/((m x)+1)) ?_).of_eq
  · intro x; simp only [Prod.exists]
  have hx : Primrec (fun y : α × (ℕ × ℕ × ℕ) => y.1) := .fst
  have hy := Primrec.snd (α := α) (β := ℕ × ℕ × ℕ)
  have hR := Primrec.fst.comp hy
  have hM := Primrec.fst.comp (Primrec.snd.comp hy)
  have hd := Primrec.snd.comp (Primrec.snd.comp hy)
  exact conditions p (he.comp hx) hR hM hd (ht.comp hx)
    (each_re g p (he.comp hx) hR hd hM (ha.comp hx) (hb.comp hx) (hm.comp hx) (ht.comp hx))

theorem global_re :
    REPred (fun z : (ℕ × ℕ) × ℕ => Entry g p z.1.1 (z.1.2+1) 1 z.1.2 (z.2+1)) :=
  entry_re g p (Primrec.fst.comp .fst) (Primrec.succ.comp (Primrec.snd.comp .fst))
    (.const 1) (Primrec.snd.comp .fst) (Primrec.succ.comp .snd)

theorem local_re :
    REPred (fun z : ((ℕ × ℕ) × ℕ) × ℕ =>
      Entry g p z.1.1.1 1 (z.1.1.2+1) z.1.2 (z.2+1)) :=
  entry_re g p (Primrec.fst.comp (Primrec.fst.comp .fst)) (.const 1)
    (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp .fst)))
    (Primrec.snd.comp .fst) (Primrec.succ.comp .snd)


private theorem exit_checks {e R M d H L i j m k : α → ℕ}
    (he : Primrec e) (hR : Primrec R) (hM : Primrec M) (hd : Primrec d)
    (hH : Primrec H) (hL : Primrec L) (hi : Primrec i) (hj : Primrec j)
    (hm : Primrec m) (hk : Primrec k) :
    REPred (fun x => L x ≤ H x*d x ∧ ‖g.pt (i x)‖ < (1:ℝ)/(k x+1) ∧
      Trial g p (e x) (R x) (d x) (L x) (i x) (j x) ∧
      (1:ℝ)/(m x+1) + (B (M x) (H x):ℝ)/(d x) < ‖g.pt (j x)‖) := by
  refine both (Primrec.nat_le.comp hL (Primrec.nat_mul.comp hH hd)).computablePred.to_re ?_
  refine both ?_ (both (trial_re g p he hR hd hL hi hj) ?_)
  · apply (pre g.near (hi.pair ((Primrec.const 1).pair
      ((Primrec.succ.comp hk).pair (.const (0,1)))))).of_eq
    intro x
    simp
  · apply (pre g.far (hj.pair ((Primrec.const 1).pair
      ((Primrec.succ.comp hm).pair ((B_primrec.comp hM hH).pair hd))))).of_eq
    intro x
    simp

private abbrev Witness := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

theorem exit_re : REPred (fun z : (ℕ × ℕ) × ℕ => Exit g p z.1.1 z.1.2 z.2) := by
  let P (z : (ℕ × ℕ) × ℕ) (w : Witness) :=
    let (R,M,d,H,L,i,j) := w
    p.bound z.1.1 R M ∧ 0 < d ∧ 4*M ≤ d ∧ 4*B M H ≤ d ∧
    L ≤ H*d ∧ ‖g.pt i‖ < (1:ℝ)/(z.2+1) ∧ Trial g p z.1.1 R d L i j ∧
      (1:ℝ)/(z.1.2+1) + (B M H:ℝ)/d < ‖g.pt j‖
  apply (enum_exists (P := P) ?_).of_eq
  · intro z
    simp only [P,Exit,Witness,Prod.exists]
  have hx := Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := Witness)
  have hy := Primrec.snd (α := (ℕ × ℕ) × ℕ) (β := Witness)
  have he := Primrec.fst.comp (Primrec.fst.comp hx)
  have hm := Primrec.snd.comp (Primrec.fst.comp hx)
  have hk := Primrec.snd.comp hx
  have hR := Primrec.fst.comp hy
  have hM := Primrec.fst.comp (Primrec.snd.comp hy)
  have hy' := Primrec.snd.comp (Primrec.snd.comp hy)
  have hd := Primrec.fst.comp hy'
  have hH := Primrec.fst.comp (Primrec.snd.comp hy')
  have hy'' := Primrec.snd.comp (Primrec.snd.comp hy')
  have hL := Primrec.fst.comp hy''
  have hi := Primrec.fst.comp (Primrec.snd.comp hy'')
  have hj := Primrec.snd.comp (Primrec.snd.comp hy'')
  exact conditions p he hR hM hd hH (exit_checks g p he hR hM hd hH hL hi hj hm hk)

end Plane.Euler
