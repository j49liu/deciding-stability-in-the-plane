import Mathlib

/-!
# A diagonal stream with a residual budget

The two components of e name a bound machine and a predictor machine.
The predictor is read in order. A failed bounded evaluation simply
leaves the state unchanged, so partial programs cause no difficulty.
-/

namespace Plane.Return.Changes
open Set Filter Encodable Denumerable Nat.Partrec Nat.Partrec.Code

def flips (g : ℕ → Bool) : Set ℕ := {t | g t ≠ g (t+1)}

def boundCode (e : ℕ) := ofNat Code e.unpair.1
def predictionCode (e : ℕ) := ofNat Code e.unpair.2

def readBound (e t : ℕ) : Option ℕ := evaln t (boundCode e) e
def readBit (e j t : ℕ) : Option ℕ := evaln t (predictionCode e) (Nat.pair e j)

def budget (e t : ℕ) : ℕ := (readBound e t).getD 0

def permitted (count b : ℕ) (old new : Bool) : Prop := count ≤ b ∨ old = new

instance (count b : ℕ) (old new : Bool) : Decidable (permitted count b old new) := by
  unfold permitted
  infer_instance

/-- Next prediction index, current guess, number of revisions. -/
abbrev State := ℕ × Bool × ℕ

def accept (v : State) (b : Bool) : State :=
  (v.1+1, b, if v.2.1 = b then v.2.2 else v.2.2+1)

def advance (e t : ℕ) (v : State) : State :=
  if (readBound e t).isSome = true then
    if (readBit e v.1 t).isSome = true then
      if permitted v.2.2 (budget e t) v.2.1 ((readBit e v.1 t).getD 0 == 0) then
        accept v ((readBit e v.1 t).getD 0 == 0)
      else v
    else v
  else v

def state (e : ℕ) : ℕ → State := Nat.rec (0,true,0) (advance e)
def stream (e t : ℕ) : Bool := (state e t).2.1
def spent (e t : ℕ) : ℕ := (state e t).2.2
def residual (e t : ℕ) : ℕ := budget e t - spent e t

theorem stream_zero (e : ℕ) : stream e 0 = true := rfl
theorem spent_zero (e : ℕ) : spent e 0 = 0 := rfl
theorem step (e t : ℕ) : state e (t+1) = advance e t (state e t) := rfl

theorem readBound_pr : Primrec₂ readBound :=
  primrec_evaln.comp ((Primrec.snd.pair ((Primrec.ofNat Code).comp
    (Primrec.fst.comp (Primrec.unpair.comp .fst)))).pair .fst)

theorem readBit_pr : Primrec (fun p : ℕ × ℕ × ℕ => readBit p.1 p.2.1 p.2.2) :=
  primrec_evaln.comp (((Primrec.snd.comp .snd).pair ((Primrec.ofNat Code).comp
    (Primrec.snd.comp (Primrec.unpair.comp .fst)))).pair
      (Primrec₂.natPair.comp .fst (Primrec.fst.comp .snd)))

theorem budget_pr : Primrec₂ budget :=
  Primrec.option_getD.comp (readBound_pr.comp .fst .snd) (.const 0)

theorem accept_pr : Primrec₂ accept :=
  let b := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst (α := State) (β := Bool)))
  let k := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst (α := State) (β := Bool)))
  (Primrec.succ.comp (Primrec.fst.comp .fst)).pair
    (Primrec.snd.pair (Primrec.ite (Primrec.eq.comp b .snd) k (Primrec.succ.comp k)))

theorem state_pr : Primrec₂ state := by
  let g (e : ℕ) (p : ℕ × State) := advance e p.1 p.2
  suffices h : Primrec₂ g from Primrec.nat_rec (.const (0,true,0)) h
  let T := ℕ × ℕ × State
  have e : Primrec (fun p : T => p.1) := .fst
  have t : Primrec (fun p : T => p.2.1) := Primrec.fst.comp .snd
  have v : Primrec (fun p : T => p.2.2) := Primrec.snd.comp .snd
  have a := readBound_pr.comp e t
  have b := readBit_pr.comp (e.pair ((Primrec.fst.comp v).pair t))
  have k := Primrec.snd.comp (Primrec.snd.comp v)
  exact Primrec.ite (Primrec.eq.comp (Primrec.option_isSome.comp a) (.const true))
    (Primrec.ite (Primrec.eq.comp (Primrec.option_isSome.comp b) (.const true))
      (Primrec.ite (PrimrecPred.or (Primrec.nat_le.comp k (budget_pr.comp e t))
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp v))
          (Primrec.beq.comp (Primrec.option_getD.comp b (.const 0)) (.const 0))))
        (accept_pr.comp v (Primrec.beq.comp (Primrec.option_getD.comp b (.const 0)) (.const 0)))
        v) v) v

theorem stream_pr : Primrec₂ stream :=
  Primrec.fst.comp (Primrec.snd.comp (state_pr.comp .fst .snd))

theorem spent_pr : Primrec₂ spent :=
  Primrec.snd.comp (Primrec.snd.comp (state_pr.comp .fst .snd))

theorem residual_pr : Primrec₂ residual :=
  Primrec.nat_sub.comp (budget_pr.comp .fst .snd) (spent_pr.comp .fst .snd)

theorem advance_cases (e t : ℕ) (v : State) :
    advance e t v = v ∨
    ∃ b r, readBound e t = some b ∧ readBit e v.1 t = some r ∧
      permitted v.2.2 b v.2.1 (r == 0) ∧ advance e t v = accept v (r == 0) := by
  cases hb : readBound e t with
  | none => exact Or.inl (by simp [advance,hb])
  | some b =>
    cases hr : readBit e v.1 t with
    | none => exact Or.inl (by simp [advance,hb,hr])
    | some r =>
      by_cases h : permitted v.2.2 b v.2.1 (r == 0)
      · exact .inr ⟨_,_,rfl,rfl,h,by simp [advance,budget,hb,hr,h]⟩
      · exact .inl (by simp [advance,budget,hb,hr,h])

theorem spent_step (e t : ℕ) :
    spent e (t+1) = if stream e t = stream e (t+1) then spent e t else spent e t + 1 := by
  unfold spent stream
  rw [step]
  rcases advance_cases e t (state e t) with h|⟨b,r,_,_,_,h⟩
  · simp [h]
  · rw [h]; rfl

theorem spent_mono (e : ℕ) : Monotone (spent e) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [spent_step]
  split <;> omega

variable {e t u : ℕ}

theorem on_flip (ht : t ∈ flips (stream e)) :
    budget e t ∈ (boundCode e).eval e ∧ spent e t ≤ budget e t := by
  rcases advance_cases e t (state e t) with h|⟨b,r,hb,_,hk,he⟩
  · exact (ht (by unfold stream; rw [step,h])).elim
  · rw [budget,hb]
    refine ⟨evaln_sound (k := t) hb,Or.resolve_right hk (fun hn => ?_)⟩
    exact ht (by unfold stream; rw [step,he]; exact hn)

theorem budget_eq (ht : t ∈ flips (stream e)) (hu : u ∈ flips (stream e)) :
    budget e t = budget e u := Part.mem_unique (on_flip ht).1 (on_flip hu).1

theorem residual_strict (e : ℕ) : StrictAntiOn (residual e) (flips (stream e)) := by
  intro t ht u hu htu
  have he : spent e (t+1) = spent e t + 1 := by rw [spent_step,ite_eq_right ht]
  have hle := spent_mono e (show t+1 ≤ u from htu)
  have hb := (on_flip hu).2
  unfold residual
  rw [budget_eq ht hu]
  omega


theorem budget_bound (ht : t ∈ flips (stream e)) :
    (flips (stream e)).Finite ∧ (flips (stream e)).ncard ≤ budget e t + 1 := by
  have hm : MapsTo (residual e) (flips (stream e)) (Iic (budget e t)) := by
    intro u hu
    rw [budget_eq ht hu]
    exact Nat.sub_le _ _
  have hi := (residual_strict e).injOn
  exact ⟨Set.Finite.of_injOn hm hi (finite_Iic _),
    (ncard_le_ncard_of_injOn _ hm hi (finite_Iic _)).trans_eq (ncard_Iic_nat _)⟩

theorem flips_finite (e : ℕ) : (flips (stream e)).Finite := by
  rcases (flips (stream e)).eq_empty_or_nonempty with h|⟨t,ht⟩
  · rw [h]; exact finite_empty
  · exact (budget_bound ht).1

theorem flips_primrec : PrimrecRel (fun e t => t ∈ flips (stream e)) :=
  PrimrecPred.not (Primrec.eq.comp (stream_pr.comp .fst .snd)
    (stream_pr.comp .fst (Primrec.succ.comp .snd)))

theorem constant_after {g : ℕ → Bool} {N : ℕ} (h : ∀ i ∈ flips g, i < N) (t : ℕ) (ht : N ≤ t) :
    g t = g N := by
  induction t,ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have he : g t = g (t+1) := by_contra fun hn => (not_lt.mpr ht) (h t hn)
    exact he.symm.trans ih

theorem converges (e : ℕ) : ∃ b, ∀ᶠ t in atTop, stream e t = b := by
  obtain ⟨N,hN⟩ := (flips_finite e).bddAbove
  refine ⟨stream e (N+1),eventually_atTop.mpr ⟨N+1,?_⟩⟩
  exact constant_after (fun _ ht => Nat.lt_succ_of_le (hN ht))

noncomputable def limit (e : ℕ) : Bool := Classical.choose (converges e)

theorem settles (e : ℕ) : ∀ᶠ t in atTop, stream e t = limit e :=
  Classical.choose_spec (converges e)

end Plane.Return.Changes
