import Plane.MarkPull
import Plane.MarkRoute

/-! # Enumerating finite sequences of centered blow-ups -/
noncomputable section
namespace Plane.Resolve.Route
open Euler
open Focal.Exact (algebraicNames Known)

def code (l : Steps) (e : ℕ) : ℕ :=
  l.foldr (fun p i => Chain.pull i p.1 p.2.2) e

def Reach (T : ℕ → Prop) (e : ℕ) :=
  ∃ l : Steps, Valid l ∧ status l none = some false ∧ T (code l e)

theorem represents {e : ℕ} {F : GermMap} (h : Chain.Represents e F) (l : Steps) :
    Chain.Represents (code l e) (raw l F) := by
  induction l with
  | nil => exact h
  | cons p l ih => exact ih.pull p.1 p.2.2

theorem code_pr : Primrec₂ code := by
  change Primrec (fun p : Steps × ℕ => code p.1 p.2)
  have hh := Primrec.fst.comp (Primrec.snd (α := Steps × ℕ) (β := Label × ℕ))
  have hp := Chain.pull_pr (Primrec.snd.comp .snd) (Primrec.fst.comp hh)
    (Primrec.snd.comp (Primrec.snd.comp hh))
  have hf := Primrec.list_foldr (h := fun (_ : Steps × ℕ) (p : Label × ℕ) =>
    Chain.pull p.2 p.1.1 p.1.2.2) .fst .snd hp.to₂
  exact hf

private theorem change_pr : Primrec₂ change := by
  change Primrec (fun p : Label × Option Bool => change p.1 p.2)
  have hp := Primrec.fst.comp (Primrec.fst (α := Label × Option Bool) (β := Bool))
  have hs := Primrec.fst.comp hp
  have ht := Primrec.fst.comp (Primrec.snd.comp hp)
  have ha := Primrec.option_some.comp (Primrec.or.comp hs (Primrec.and.comp .snd ht))
  apply (Primrec.option_casesOn (g := fun p : Label × Option Bool =>
    fun b => some (p.1.1 || (b && p.1.2.1))) .snd (.const (some false)) ha.to₂).of_eq
  rintro ⟨p,_|b⟩ <;> rfl

theorem status_pr : Primrec₂ status := by
  change Primrec (fun p : Steps × Option Bool => status p.1 p.2)
  exact Primrec.list_foldr (h := fun _ p => change p.1 p.2) .fst .snd
    (change_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))

theorem good_re : REPred Good := by
  have hs := Primrec.fst (α := Bool) (β := Bool × ℕ)
  have hr := Primrec.snd (α := Bool) (β := Bool × ℕ)
  have ht := Primrec.fst.comp hr
  have hv := Known.code algebraicNames (Primrec.snd.comp hr)
  have h₁ := (Primrec.eq.comp ht (.const true)).computablePred.to_re
  have h₀ := ((Primrec.eq.comp hs (.const false)).and
    (Primrec.eq.comp ht (.const false))).computablePred.to_re
  apply (either (both h₁ (hv.eq_re (Known.zero _))) (both h₀ (hv.ne_re (Known.zero _)))).of_eq
  rintro ⟨s,t,i⟩
  cases s <;> cases t <;> simp [Good,Isolates.Level.read]

theorem valid_re : REPred Valid := by
  let p : Label := (false,false,0)
  apply (enum_all (P := fun l : Steps => fun i => Good (l.getD i p))
    Primrec.list_length (Euler.pre good_re (Primrec.list_getD p))).of_eq
  intro l
  constructor
  · intro h q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hq
    simpa only [List.getD_eq_getElem _ _ hi] using h i hi
  intro h i hi
  rw [List.getD_eq_getElem _ _ hi]
  exact h _ (List.getElem_mem hi)

theorem reach_re {T : ℕ → Prop} (hT : REPred T) : REPred (Reach T) := by
  let d (n : ℕ) := (Encodable.decode (α := Steps) n).getD []
  have hd : Primrec d := Primrec.option_getD.comp .decode (.const [])
  have hl := hd.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have hs := (Primrec.eq.comp (status_pr.comp hl (.const none))
    (.const (some false))).computablePred.to_re
  have hc := Euler.pre hT (code_pr.comp hl .fst)
  apply (enum_exists (P := fun e n => Valid (d n) ∧ status (d n) none = some false ∧
    T (code (d n) e)) (both (Euler.pre valid_re hl) (both hs hc))).of_eq
  intro e
  constructor
  · rintro ⟨n,h⟩
    exact ⟨d n,h⟩
  rintro ⟨l,h⟩
  exact ⟨Encodable.encode l,by simpa only [d,Encodable.encodek,Option.getD_some] using h⟩

end Plane.Resolve.Route
