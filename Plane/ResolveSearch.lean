import Plane.ResolveGrid

/-!
# A uniform search for an entire finite tree

A certificate may give extra candidate directions. Each extra direction
is simply checked one level down. Both real charts are searched.
-/
noncomputable section
namespace Plane.Resolve
open Euler Euler.Net AlgebraicSeries BlowupJet Focal.Exact Rates.Universal

def Clear (e : ℕ) := query machine Nonzero e 0 0

def Side (P : ℕ → Prop) (e m t : ℕ) (s : Bool) :=
  ∃ w : Candidates, Cover m t s w ∧ ∀ i < w.length,
    P (BlowupJet.next e (false,s,(w.getD i (0,0)).1))

def StepTest (P : ℕ → Prop) (e : ℕ) :=
  Clear e ∨ query machine Zero e 0 0 ∧ ∃ m, OrderAt e (false,false,0) m ∧
    ∃ t, Isolates.Valid machine e m t ∧ Side P e m t false ∧ Side P e m t true

def search : ℕ → ℕ → Prop
  | 0 => Clear
  | n+1 => StepTest (search n)

theorem clear_re : REPred Clear :=
  query_re machine_re nonzero_re .id (.const _) (.const _)

theorem use_re {α : Type} [Primcodable α] {p e : α → ℕ}
    (hp : Primrec p) (he : Primrec e) {V : ℕ → ℕ → Prop} (hv : Scalar.Enumerable V) :
    REPred (fun i => V (p i) (e i)) :=
  Euler.pre (P := fun q : ℕ × ℕ => V q.1 q.2) hv (hp.pair he)

theorem side_re {α : Type} [Primcodable α] {p e m t : α → ℕ}
    (hp : Primrec p) (he : Primrec e) (hm : Primrec m) (ht : Primrec t) (s : Bool) :
    REPred (fun i => Side (U (p i)) (e i) (m i) (t i) s) := by
  apply enum_exists
  apply both (cover_re (hm.comp .fst) (ht.comp .fst) .snd s)
  apply enum_all (Primrec.list_length.comp .snd)
  have hx := Primrec.fst.comp (Primrec.fst (α := α × Candidates) (β := ℕ))
  have hi := (Primrec.list_getD (0,0)).comp
    (Primrec.snd.comp (Primrec.fst (α := α × Candidates) (β := ℕ))) .snd
  have hn := next_pr.comp (he.comp hx)
    ((Primrec.const false).pair ((Primrec.const s).pair (Primrec.fst.comp hi)))
  have h := use_re (hp.comp hx) hn enumerable
  exact h

theorem step_re : Scalar.Enumerable (fun p => StepTest (U p)) := by
  apply either (Euler.pre clear_re .snd)
  apply both (query_re machine_re zero_re .snd (.const 0) (.const 0))
  apply enum_exists
  apply both (Euler.pre orderAt_re ((Primrec.snd.comp .fst).pair
    ((Primrec.const (false,false,0)).pair .snd)))
  apply enum_exists
  have hx := Primrec.fst.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ))
  have hp := Primrec.fst.comp hx
  have he := Primrec.snd.comp hx
  have hm := Primrec.snd.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ))
  exact both (table_re machine_re he hm .snd)
    (both (side_re hp he hm .snd false) (side_re hp he hm .snd true))

theorem search_re : Scalar.Enumerable search := by
  have h : Scalar.Enumerable (fun _ => Clear) := Euler.pre clear_re .snd
  obtain ⟨f,_,hf⟩ := universal h
  obtain ⟨g,hg,he⟩ := universal step_re
  have hp : Primrec (fun n : ℕ => g^[n] (f 0)) :=
    Primrec.nat_iterate (h := fun _ => g) .id (.const _) (hg.comp .snd)
  have hi (n : ℕ) : search n = U (g^[n] (f 0)) := by
    induction n with
    | zero => exact funext fun e => propext (hf 0 e)
    | succ n ih =>
      rw [search,ih,Function.iterate_succ_apply']
      exact funext fun e => propext (he _ e)
  apply (use_re (hp.comp (Primrec.fst (β := ℕ))) .snd enumerable).of_eq
  intro i
  rw [hi i.1]

theorem accepts_re : REPred (fun e => ∃ n, search n e) := by
  apply enum_exists
  exact Euler.pre (P := fun q : ℕ × ℕ => search q.1 q.2) search_re
    (Primrec.snd.pair .fst)

end Plane.Resolve
