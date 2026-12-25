import Plane.ReturnChanges

/-!
# No computable prediction bound for the diagonal limit

On an index coding a total prediction stream and a correct bound on
its revisions, any requested change fits the budget. Consequently the
simulation reads arbitrarily late predictions. Its eventual output is
the complement of theirs.
-/

namespace Plane.Return.Changes
open Set Filter Encodable Denumerable Nat.Partrec Nat.Partrec.Code

def past (g : ℕ → Bool) (j : ℕ) := flips g ∩ Iio (j-1)

variable {g : ℕ → Bool} {j b e : ℕ} {v : State}

lemma past_finite (g : ℕ → Bool) (j : ℕ) : (past g j).Finite :=
  (finite_Iio _).subset inter_subset_right

lemma past_le (g : ℕ → Bool) (j : ℕ) :
    (past g j).ncard ≤ (past g (j+1)).ncard :=
  ncard_le_ncard (inter_subset_inter_right _ (Iio_subset_Iio (show j-1 ≤ j+1-1 by omega))) (past_finite _ _)

lemma past_strict (h : j ∈ flips g) : (past g (j+1)).ncard+1 ≤ (past g (j+2)).ncard := by
  have hn : j ∉ past g (j+1) := by simp [past]
  rw [← ncard_insert_of_notMem hn (past_finite _ _)]
  apply ncard_le_ncard _ (past_finite _ _)
  rintro i (rfl | ⟨hi,hj⟩)
  · exact ⟨h,by simp⟩
  · exact ⟨hi,lt_trans hj (show j+1-1 < j+2-1 by omega)⟩

/-- The number of changes observed among j completed predictions
bounds the number of revisions, up to the initial default. -/
structure Good (g : ℕ → Bool) (v : State) : Prop where
  initial : v.1 = 0 → v.2.2 = 0
  previous : ∀ j : ℕ, v.1 = j+1 → v.2.1 = !g j
  count : v.2.2 ≤ (past g v.1).ncard + 1

theorem Good.room (h : Good g v) (hne : v.2.1 ≠ !g v.1) :
    v.2.2 ≤ (past g (v.1+1)).ncard := by
  cases he : v.1 with
  | zero => rw [h.initial he]; exact Nat.zero_le _
  | succ j =>
    have hf : j ∈ flips g := by
      intro heq
      apply hne
      rw [he,← show g j = g (j+1) from heq]
      exact h.previous j he
    exact h.count.trans (by rw [he]; exact past_strict hf)

theorem Good.can_accept (h : Good g v) (hfin : (flips g).Finite)
    (hb : (flips g).ncard ≤ b) : permitted v.2.2 b v.2.1 (!g v.1) := by
  rcases eq_or_ne v.2.1 (!g v.1) with he|he
  · exact .inr he
  · exact .inl ((h.room he).trans ((ncard_le_ncard inter_subset_left hfin).trans hb))

theorem Good.next (h : Good g v) : Good g (accept v (!g v.1)) := by
  refine ⟨fun he => (Nat.succ_ne_zero _ he).elim,fun j he => ?_,?_⟩
  · exact congrArg (fun k => !g k) (Nat.succ.inj he)
  · unfold accept
    dsimp only
    split
    next => exact h.count.trans (Nat.add_le_add_right (past_le g _) 1)
    next he => exact Nat.add_le_add_right (h.room he) _

def encodeBit (b : Bool) : ℕ := bif b then 1 else 0

theorem complement (b : Bool) : (encodeBit b == 0) = !b := by cases b <;> rfl

structure Names (e b : ℕ) (g : ℕ → Bool) : Prop where
  bound : b ∈ (boundCode e).eval e
  predictor : ∀ j, encodeBit (g j) ∈ (predictionCode e).eval (Nat.pair e j)

theorem Names.good (h : Names e b g) (t : ℕ) : Good g (state e t) := by
  induction t with
  | zero =>
    refine ⟨fun _ => rfl,fun j he => (Nat.succ_ne_zero j he.symm).elim,Nat.zero_le _⟩
  | succ t ih =>
    rw [step]
    rcases advance_cases e t (state e t) with he|⟨_,r,_,hr,_,he⟩
    · rwa [he]
    · have hx : r = encodeBit (g (state e t).1) :=
        Part.mem_unique (evaln_sound (k := t) hr) (h.predictor _)
      rw [he,hx,complement]
      exact ih.next

theorem cursor_mono (e : ℕ) : Monotone (fun t => (state e t).1) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [step]
  rcases advance_cases e t (state e t) with h|⟨_,_,_,_,_,h⟩
  · rw [h]
  · rw [h]; exact Nat.le_succ _

theorem Names.read_all (h : Names e b g) (hfin : (flips g).Finite)
    (hb : (flips g).ncard ≤ b) (j : ℕ) :
    ∀ᶠ t in atTop, j ≤ (state e t).1 := by
  induction j with
  | zero => exact .of_forall fun _ => Nat.zero_le _
  | succ j ih =>
    obtain ⟨t,ht⟩ := evaln_complete.mp h.bound
    obtain ⟨s,hs⟩ := evaln_complete.mp (h.predictor j)
    obtain ⟨u,hu,htu,hsu⟩ := (ih.and ((eventually_ge_atTop t).and (eventually_ge_atTop s))).exists
    have hu' : j+1 ≤ (state e (u+1)).1 := by
      rcases hu.eq_or_lt with he|he
      · have h1 : readBound e u = some b := evaln_mono htu ht
        have h2 : readBit e (state e u).1 u = some (encodeBit (g (state e u).1)) := by
          rw [← he]; exact evaln_mono hsu hs
        have hh := (h.good u).can_accept hfin hb
        rw [step]
        simp only [advance,budget,h1,h2,Option.isSome_some,↓reduceIte,Option.getD_some,complement,hh]
        exact Nat.succ_le_succ hu
      · exact he.trans_le (cursor_mono e (Nat.le_succ _))
    filter_upwards [eventually_ge_atTop (u+1)] with v hv using hu'.trans (cursor_mono e hv)

theorem Names.opposite (h : Names e b g) (hfin : (flips g).Finite)
    (hb : (flips g).ncard ≤ b) {c : Bool} (hg : ∀ᶠ j in atTop, g j = c) :
    ∀ᶠ t in atTop, stream e t = !c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  filter_upwards [h.read_all hfin hb (N+1)] with t ht
  let j := (state e t).1 - 1
  have hj : N ≤ j := by unfold j; omega
  have he : (state e t).1 = j+1 := by unfold j; omega
  exact ((h.good t).previous j he).trans (congrArg Bool.not (hN j hj))


/-- Pairing codes suffices to obtain a diagonal index. No appeal to a
fixed-point theorem for programs is necessary. -/
theorem names {p : ℕ → ℕ → Bool} {B : ℕ → ℕ} (hp : Computable₂ p) (hb : Computable B) :
    ∃ e, Names e (B e) (p e) := by
  have hf : Computable (fun n : ℕ => encodeBit (p n.unpair.1 n.unpair.2)) := by
    have hx := hp.comp (Primrec.fst.comp Primrec.unpair).to_comp
      (Primrec.snd.comp Primrec.unpair).to_comp
    exact Computable.cond hx (.const _) (.const _)
  obtain ⟨a,ha⟩ := exists_code.mp (Partrec.nat_iff.mp
    (show Partrec (fun n => Part.some (B n)) from hb))
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp
    (show Partrec (fun n => Part.some (encodeBit (p n.unpair.1 n.unpair.2))) from hf))
  let e := Nat.pair (encode a) (encode c)
  have h1 : boundCode e = a := by simp [boundCode,e]
  have h2 : predictionCode e = c := by simp [predictionCode,e]
  refine ⟨e,⟨?_,fun j => ?_⟩⟩
  · rw [h1,ha]
    exact Part.mem_some _
  · simp [h2,hc]

theorem diagonal {p : ℕ → ℕ → Bool} {B : ℕ → ℕ} (hp : Computable₂ p) (hb : Computable B)
    (hconv : ∀ e, ∀ᶠ t in atTop, p e t = limit e)
    (hfin : ∀ e, (flips (p e)).Finite)
    (hbound : ∀ e, (flips (p e)).ncard ≤ B e) : False := by
  obtain ⟨e,he⟩ := names hp hb
  obtain ⟨t,ht,ht'⟩ := ((settles e).and (he.opposite (hfin e) (hbound e) (hconv e))).exists
  have : limit e = !limit e := ht.symm.trans ht'
  cases h : limit e <;> simp [h] at this

theorem finite_if_converges {g : ℕ → Bool} {b : Bool}
    (h : ∀ᶠ t in atTop, g t = b) : (flips g).Finite := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  refine (finite_Iio n).subset fun t ht => show t < n from lt_of_not_ge fun h' => ?_
  exact ht ((hn t h').trans (hn _ (h'.trans (Nat.le_succ _))).symm)

/-- A converging computable predictor of the diagonal limit exceeds
every proposed computable bound on the number of changes somewhere. -/
theorem exceeds {p : ℕ → ℕ → Bool} (hp : Computable₂ p)
    (hconv : ∀ e, ∀ᶠ t in atTop, p e t = limit e)
    {B : ℕ → ℕ} (hb : Computable B) :
    ∃ e, B e < (flips (p e)).ncard := by
  by_contra! h
  exact diagonal hp hb hconv (fun e => finite_if_converges (hconv e)) h

theorem no_bounded_predictor :
    ¬∃ (p : ℕ → ℕ → Bool) (B : ℕ → ℕ), Computable₂ p ∧ Computable B ∧
      ∀ e, (∀ᶠ t in atTop, p e t = limit e) ∧ (flips (p e)).ncard ≤ B e := by
  rintro ⟨p,B,hp,hb,h⟩
  obtain ⟨e,he⟩ := exceeds hp (fun e => (h e).1) hb
  exact (not_lt.mpr (h e).2) he

end Plane.Return.Changes
