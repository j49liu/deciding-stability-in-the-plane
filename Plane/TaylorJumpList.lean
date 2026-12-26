import Plane.TaylorJumpRules

/-! # Certifying a finite table of earlier answers -/
namespace Plane.Jump
open Encodable

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem Semi.some {P : α → β → Prop} [Inhabited β]
    (h : Semi (fun p : α × β => P p.1 p.2)) : Semi (fun x => ∃ y, P x y) := by
  let read := fun n => (decode (α := β) n).getD default
  have hr : Primrec read := Primrec.option_getD.comp .decode (.const _)
  apply (Semi.exists (P := fun a n => P a (read n))
    (h.pre (Primrec.fst.pair (hr.comp .snd)))).of_eq
  intro x
  exact ⟨fun ⟨n,hn⟩ => ⟨_,hn⟩,fun ⟨y,hy⟩ => ⟨encode y,by simpa [read] using hy⟩⟩

theorem Semi.list {P : α → β → Prop} {L : α → List β} [Inhabited β]
    (hl : Primrec L) (h : Semi (fun p : α × β => P p.1 p.2)) :
    Semi (fun x => ∀ y ∈ L x, P x y) := by
  have hp := h.pre (Primrec.fst.pair
    ((Primrec.list_getD default).comp (hl.comp .fst) .snd))
  apply (Semi.all (P := fun x n => P x ((L x).getD n default))
    (Primrec.list_length.comp hl) hp).of_eq
  intro x
  constructor
  · intro hn y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    have hh := hn i hi
    rw [List.getD_eq_getElem _ _ hi] at hh
    exact hh
  intro hh n hn
  rw [List.getD_eq_getElem _ _ hn]
  exact hh _ (List.getElem_mem _)

theorem member_re {L : α → List β} {f : α → β} (hl : Primrec L) (hf : Primrec f) :
    REPred (fun x => f x ∈ L x) := by
  apply (Primrec.eq.exists_mem_list.comp hl hf).computablePred.to_re.of_eq
  simp

def read {β : Type} [Primcodable β] [Inhabited β] (n : ℕ) := (decode (α := β) n).getD default

theorem read_pr [Inhabited β] : Primrec (read (β := β)) :=
  Primrec.option_getD.comp .decode (.const _)

@[simp] theorem read_encode [Inhabited β] (x : β) : read (encode x) = x := by
  simp [read]

end Plane.Jump
