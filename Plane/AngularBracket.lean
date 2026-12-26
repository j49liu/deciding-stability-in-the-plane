import Plane.AngularUpper

/-! # Uniform enumeration of finite collections of disjoint brackets -/

noncomputable section
namespace Plane.Angular
open Set Scalar Numeric Euler Euler.Net Probe
open Probe.Exit (Ratio number)

abbrev Pair := Ratio × Ratio

def interval (p : Pair) := uIcc (number p.1) (number p.2)

private def Before (p q : Pair) :=
  max (number p.1) (number p.2) < min (number q.1) (number q.2)

private theorem separate (p q : Pair) :
    Before p q ∨ Before q p ↔ Disjoint (interval p) (interval q) := by
  simp only [Before,interval,uIcc,Icc,disjoint_left,mem_ofPred_eq]
  constructor
  · rintro (h|h) x hx hy
    · exact h.not_ge (hy.1.trans hx.2)
    · exact h.not_ge (hx.1.trans hy.2)
  · intro h
    by_contra! hn
    exact h (a := max (min (number p.1) (number p.2)) (min (number q.1) (number q.2)))
      ⟨le_max_left ..,max_le (min_le_max ..) hn.1⟩
      ⟨le_max_right ..,max_le hn.2 (min_le_max ..)⟩

variable {α : Type} [Primcodable α]

theorem number_lt {p q : α → Ratio} (hp : Primrec p) (hq : Primrec q) :
    PrimrecPred (fun a => number (p a) < number (q a)) :=
  (ltQ_pr.comp (rat_pr.comp (Primrec.fst.comp hp) (Primrec.snd.comp hp))
    (rat_pr.comp (Primrec.fst.comp hq) (Primrec.snd.comp hq))).of_eq
    fun _ => by simp [ltQ_iff,number]

private theorem before_pr {p q : α → Pair} (hp : Primrec p) (hq : Primrec q) :
    PrimrecPred (fun a => Before (p a) (q a)) := by
  simp only [Before,max_lt_iff,lt_min_iff]
  exact ((number_lt (Primrec.fst.comp hp) (Primrec.fst.comp hq)).and
    (number_lt (Primrec.snd.comp hp) (Primrec.fst.comp hq))).and
    ((number_lt (Primrec.fst.comp hp) (Primrec.snd.comp hq)).and
    (number_lt (Primrec.snd.comp hp) (Primrec.snd.comp hq)))

def AtLeast (L R : ℕ × Ratio → Prop) (e k : ℕ) :=
  ∃ w : List Pair, ∀ i < k,
    L (e,(w.getD i default).1) ∧ R (e,(w.getD i default).2) ∧
    ∀ j < k, i = j ∨ Disjoint (interval (w.getD i default)) (interval (w.getD j default))

variable {L R : ℕ × Ratio → Prop}

theorem atLeast_re (hl : REPred L) (hr : REPred R) : Enumerable (AtLeast L R) := by
  unfold Enumerable AtLeast
  apply enum_exists
  have hx := Primrec.fst (α := ℕ × ℕ) (β := List Pair)
  have hy := Primrec.snd (α := ℕ × ℕ) (β := List Pair)
  have hk := Primrec.snd.comp hx
  apply enum_all hk
  have he := (Primrec.fst.comp hx).comp (Primrec.fst (β := ℕ))
  have hpair := (Primrec.list_getD (default : Pair)).comp (hy.comp (Primrec.fst (β := ℕ))) .snd
  refine both (Euler.pre hl (he.pair (Primrec.fst.comp hpair))) ?_
  refine both (Euler.pre hr (he.pair (Primrec.snd.comp hpair))) ?_
  apply enum_all (hk.comp .fst)
  have ha := hpair.comp (Primrec.fst (β := ℕ))
  have hb := (Primrec.list_getD (default : Pair)).comp
    (hy.comp (Primrec.fst.comp (Primrec.fst (α := ((ℕ × ℕ) × List Pair) × ℕ) (β := ℕ)))) .snd
  have hu := ((before_pr ha hb).or (before_pr hb ha)).of_eq (fun _ => separate _ _)
  exact ((Primrec.eq.comp (Primrec.snd.comp .fst) .snd).or hu).computablePred.to_re

def Many {X : Type} (S : Set X) (k : ℕ) :=
  ∃ z : Fin k → X, Function.Injective z ∧ ∀ i, z i ∈ S

theorem infinite_iff {X : Type} (S : Set X) : S.Infinite ↔ ∀ k, Many S k := by
  constructor
  · intro hi k
    let g := hi.natEmbedding S
    exact ⟨fun i => (g i.val).val,fun i j h => Fin.ext (g.injective (Subtype.ext h)),
      fun i => (g i.val).property⟩
  · intro h hf
    let := hf.fintype
    obtain ⟨z,hz,h⟩ := h (Fintype.card S+1)
    let g : Fin (Fintype.card S+1) → S := fun i => ⟨z i,h i⟩
    have hg : Function.Injective g := fun i j h => hz (congrArg Subtype.val h)
    simpa using Fintype.card_le_of_injective _ hg

def Roots (P : ℝ → ℝ) := {r | 0 < r ∧ P r = r}

theorem atLeast_iff {P : ℝ → ℝ} (g : Return.Global P)
    (hh : ∀ r, 0 < r → P r = r → Return.Hyperbolic P r) {e : ℕ}
    (hl : ∀ q, L (e,q) ↔ 0 < number q ∧ P (number q) < number q)
    (hr : ∀ q, R (e,q) ↔ 0 < number q ∧ number q < P (number q)) (k : ℕ) :
    AtLeast L R e k ↔ Many (Roots P) k := by
  change _ ↔ ∃ z : Fin k → ℝ, Function.Injective z ∧ ∀ i, 0 < z i ∧ P (z i) = z i
  rw [g.brackets_iff hh]
  constructor
  · rintro ⟨w,hw⟩
    let u (i : Fin k) := w.getD i.val default
    let q (t : Ratio) := (t.1:ℚ)/t.2
    have he (t : Ratio) : (q t:ℝ) = number t := by simp [q,number]
    refine ⟨fun i => q (u i).1,fun i => q (u i).2,fun i => ?_,fun i j hn => ?_⟩
    · have hx := (hl _).mp (hw _ i.isLt).1
      have hy := (hr _).mp (hw _ i.isLt).2.1
      simp only [Return.Global.Bracket,he]
      exact ⟨hx.1,hy.1,hx.2,hy.2⟩
    · simp only [he]
      exact ((hw _ i.isLt).2.2 _ j.isLt).resolve_left (fun h => hn (Fin.ext h))
  · rintro ⟨q,r,h,hd⟩
    choose p hp using fun i => ratio_of_pos (h i).1
    choose t ht using fun i => ratio_of_pos (h i).2.1
    let w := List.ofFn (fun i : Fin k => (p i,t i))
    have hu (i) (hi : i < k) : w.getD i default = (p ⟨i,hi⟩,t ⟨i,hi⟩) := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left hi]
      rfl
    refine ⟨w,fun i hi => ?_⟩
    rw [hu i hi,hl,hr,hp,ht]
    refine ⟨⟨(h _).1,(h _).2.2.1⟩,⟨(h _).2.1,(h _).2.2.2⟩,fun j hj => ?_⟩
    by_cases he : i = j
    · exact .inl he
    right
    simp only [hu j hj,interval,hp,ht]
    exact hd (show (⟨i,hi⟩ : Fin k) ≠ ⟨j,hj⟩ from fun hh => he (congrArg Fin.val hh))

end Plane.Angular
