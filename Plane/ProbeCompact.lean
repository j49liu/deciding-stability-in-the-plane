import Plane.ProbeLocal

namespace Plane.Probe
open Euler Euler.Net Scalar Numeric Set Metric Filter Topology

variable {α β : Type} [Primcodable α]
  {D : Region α} {P : Region α}

theorem Tested.exists_ [Denumerable β] {R : α → β → Pt → Prop}
    (h : Tested (fun a : α × β => D a.1) (fun a x => R a.1 a.2 x)) :
    Tested D (fun a x => ∃ b, R a b x) := by
  obtain ⟨T,ht,hs,hc⟩ := h
  have hr : REPred (fun z : Input α => ∃ b, T ((z.1,b),z.2)) :=
    enum_exists (pre ht (((Primrec.fst.comp .fst).pair .snd).pair (Primrec.snd.comp .fst)))
  refine ⟨_,hr,?_,?_⟩
  · rintro a x hx i d hi ⟨b,hb⟩
    exact ⟨b,hs (a,b) x hx i d hi hb⟩
  rintro a x hx ⟨b,hb⟩
  exact (hc (a,b) x hx hb).mono fun _ _ hv => ⟨b,hv⟩

theorem Tested.weaken {D' : Region α} (h : Tested D P) (hh : ∀ a x, D' a x → D a x) :
    Tested D' P := by
  obtain ⟨T,ht,hs,hc⟩ := h
  exact ⟨T,ht,fun a x hx => hs a x (hh a x hx),fun a x hx => hc a x (hh a x hx)⟩

theorem Tested.const {q : α → Prop} (h : REPred q) : Tested D (fun a _ => q a) :=
  ⟨_,pre h .fst,fun _ _ _ _ _ _ hv => hv,fun _ _ _ hv => Close.pure fun _ _ => hv⟩

def UnitDomain (d : α → Prop) : Region α := fun a x => d a ∧ ‖x‖ ≤ 1

def All (T : Input α → Prop) (a : α) :=
  ∃ d : ℕ, 0 < d ∧ ∀ j < count 1 1 d, T (a,net 1 1 d j,d)

theorem all_re {T : Input α → Prop} (ht : REPred T) : REPred (All T) := by
  unfold All
  refine enum_exists (both (Primrec.nat_lt.comp (.const 0) .snd).computablePred.to_re ?_)
  refine enum_all (count_pr.comp ((Primrec.const 1).pair ((Primrec.const 1).pair .snd))) ?_
  have hd : Primrec (fun z : (α × ℕ) × ℕ => z.1.2) := Primrec.snd.comp .fst
  exact pre ht ((Primrec.fst.comp .fst).pair ((net_pr.comp
    ((Primrec.const 1).pair ((Primrec.const 1).pair (hd.pair .snd)))).pair hd))

theorem Tested.compact {p : α → Prop} (h : Tested (UnitDomain p) P) :
    ∃ A : α → Prop, REPred A ∧ ∀ a, p a → (A a ↔ ∀ x, ‖x‖ ≤ 1 → P a x) := by
  obtain ⟨T,ht,hs,hc⟩ := h
  refine ⟨All T,all_re ht,fun a ha => ⟨?_,?_⟩⟩
  · rintro ⟨d,hd,h⟩ x hx
    obtain ⟨j,hj,hj'⟩ := cover 1 1 d one_pos hd x (by simpa)
    exact hs a x ⟨ha,hx⟩ _ d hj' (h j hj)
  intro H
  let K := closedBall (0:Pt) 1
  have hv (x : K) := hc a x.val ⟨ha,mem_closedBall_zero_iff.mp x.property⟩
    (H _ (mem_closedBall_zero_iff.mp x.property))
  choose r hr N hN using hv
  obtain ⟨s,hs⟩ := (isCompact_closedBall (0:Pt) 1).elim_finite_subcover
    (fun x : K => ball x.val (r x)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  obtain ⟨M,hM⟩ := (s.finite_toSet.image N).bddAbove
  refine ⟨M+1,Nat.succ_pos _,fun j hj => ?_⟩
  have hk := inside 1 1 (M+1) one_pos (Nat.succ_pos _) j hj
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hs (mem_closedBall_zero_iff.mpr (by simpa using hk)))
  obtain ⟨hx,h'⟩ := mem_iUnion.mp hx
  exact hN x _ _ (le_trans (hM ⟨x,hx,rfl⟩) (Nat.le_succ _)) h'

end Plane.Probe
