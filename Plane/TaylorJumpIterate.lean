import Plane.TaylorJumpFinite
import Plane.TaylorJumpList

/-! # A single finite certificate for a whole computation tree -/
namespace Plane.Jump
open Encodable

theorem apply_rule {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    {P : ℕ → β → Prop} {T : (β → Prop) → α → Prop}
    (hp : Semi (fun p : ℕ × β => P p.1 p.2))
    (hf : ∀ x, FiniteUse (fun Y => T Y x))
    (ht : ∀ {Y : ℕ → β → Prop}, REPred (fun p : ℕ × β => Y p.1 p.2) →
      Semi (fun p : ℕ × α => T (Y p.1) p.2)) :
    Semi (fun p : ℕ × α => T (P p.1) p.2) := by
  let Y (i : ℕ) (x : β) := x ∈ (read i : List β)
  have hY : REPred (fun p : ℕ × β => Y p.1 p.2) :=
    member_re (read_pr.comp .fst) .snd
  have hs : Semi (fun p : (ℕ × α) × List β => T (fun q => q ∈ p.2) p.1.2) := by
    apply ((ht hY).pre ((Primrec.encode.comp .snd).pair (Primrec.snd.comp .fst))).of_eq
    simp [Y]
  have hl : Semi (fun p : (ℕ × α) × List β => ∀ q ∈ p.2, P p.1.1 q) := by
    apply Semi.list .snd
    exact hp.pre ((Primrec.fst.comp (Primrec.fst.comp .fst)).pair .snd)
  apply (Semi.some (P := fun p : ℕ × α => fun L : List β =>
    (∀ q ∈ L, P p.1 q) ∧ T (fun q => q ∈ L) p.2) (hl.both hs)).of_eq
  intro p
  constructor
  · rintro ⟨L,hL,h⟩
    exact (hf _).mono hL h
  intro h
  obtain ⟨L,hL,hu⟩ := hf _ _ h
  exact ⟨L,hL,hu _ (fun _ => id)⟩

variable {D : Type} {base : D → Prop} {T : (D → Prop) → D → Prop}

def Valid (base : D → Prop) (T : (D → Prop) → D → Prop) (w : List (ℕ × D)) :=
  ∀ p ∈ w, (p.1 = 0 ∧ base p.2) ∨
    (0 < p.1 ∧ T (fun y => (p.1-1,y) ∈ w) p.2)

theorem Valid.sound (hf : ∀ x, FiniteUse (fun Y => T Y x))
    {w : List (ℕ × D)} (hw : Valid base T w) (n : ℕ) (x : D) (h : (n,x) ∈ w) :
    (T^[n] base) x := by
  induction n generalizing x with
  | zero => exact ((hw _ h).resolve_right (fun h => lt_irrefl _ h.1)).2
  | succ n ih =>
    have hh := ((hw _ h).resolve_left (fun h => Nat.succ_ne_zero _ h.1)).2
    rw [Function.iterate_succ_apply']
    exact (hf _).mono (fun y hy => ih y hy) hh


theorem valid_complete (hf : ∀ x, FiniteUse (fun Y => T Y x))
    (n : ℕ) (L : List D) (h : ∀ x ∈ L, (T^[n] base) x) :
    ∃ w, Valid base T w ∧ ∀ x ∈ L, (n,x) ∈ w := by
  induction n generalizing L with
  | zero =>
    refine ⟨L.map (Prod.mk 0),?_,fun x hx => List.mem_map_of_mem hx⟩
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact .inl ⟨rfl,h x hx⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨l,hl,hq⟩ := FiniteUse.list (R := T) hf L (T^[n] base) h
    obtain ⟨w,hw,he⟩ := ih l hl
    let u := L.map (Prod.mk (n+1))
    refine ⟨u ++ w,?_,fun x hx => List.mem_append.mpr (.inl (List.mem_map_of_mem hx))⟩
    intro p hp
    rcases List.mem_append.mp hp with hu|hv
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
      exact .inr ⟨Nat.succ_pos _,hq (fun y => (n,y) ∈ u ++ w)
        (fun y hy => List.mem_append.mpr (.inr (he y hy))) x hx⟩
    rcases hw p hv with hh|⟨hn,ht⟩
    · exact .inl hh
    exact .inr ⟨hn,(hf p.2).mono (fun _ hy => List.mem_append.mpr (.inr hy)) ht⟩


variable [Primcodable D] [Inhabited D]

theorem valid_semi (hb : Semi base)
    (ht : ∀ {Y : ℕ → D → Prop}, REPred (fun p : ℕ × D => Y p.1 p.2) →
      Semi (fun p : ℕ × D => T (Y p.1) p.2)) : Semi (Valid base T) := by
  let Y := fun (i : ℕ) (x : D) =>
    let v := read (β := List (ℕ × D) × ℕ) i
    (v.2,x) ∈ v.1
  have hu := (read_pr (β := List (ℕ × D) × ℕ)).comp (Primrec.fst (β := D))
  have hy : REPred (fun p : ℕ × D => Y p.1 p.2) :=
    member_re (Primrec.fst.comp hu) ((Primrec.snd.comp hu).pair .snd)
  have hp := Primrec.snd (α := List (ℕ × D)) (β := ℕ × D)
  have hn := Primrec.fst.comp hp
  have hx := Primrec.snd.comp hp
  have hg := Primrec.encode.comp (Primrec.fst.pair (Primrec.nat_sub.comp hn (.const 1)))
  have ha := Semi.of_re (Primrec.eq.comp hn (.const 0)).computablePred.to_re
  have hd := Semi.of_re (Primrec.nat_lt.comp (.const 0) hn).computablePred.to_re
  unfold Valid
  apply Semi.list .id
  apply ((ha.both (hb.pre hx)).either (hd.both ((ht hy).pre (hg.pair hx)))).of_eq
  intro p
  simp only [Y,read_encode]

theorem iterate (hb : Semi base) (hf : ∀ x, FiniteUse (fun Y => T Y x))
    (ht : ∀ {Y : ℕ → D → Prop}, REPred (fun p : ℕ × D => Y p.1 p.2) →
      Semi (fun p : ℕ × D => T (Y p.1) p.2)) :
    Semi (fun p : ℕ × D => (T^[p.1] base) p.2) := by
  have hm : REPred (fun q : (ℕ × D) × List (ℕ × D) => q.1 ∈ q.2) := member_re .snd .fst
  apply (Semi.some (P := fun p : ℕ × D => fun w => p ∈ w ∧ Valid base T w)
    ((Semi.of_re hm).both ((valid_semi hb ht).pre .snd))).of_eq
  rintro ⟨n,x⟩
  constructor
  · rintro ⟨w,he,hw⟩
    exact hw.sound hf n x he
  intro h
  obtain ⟨w,hw,he⟩ := valid_complete (base := base) hf n [x] (by simpa using h)
  exact ⟨w,he x (by simp),hw⟩

end Plane.Jump
