import Plane.AlgebraicSeriesGuessBound
import Plane.ProbeEither

/-!
# A stabilizing search for a geometric bound

A coefficient violating the proposed bound is a finite witness.
The counter advances only when a bounded computation finds a witness.
-/
namespace Plane.AlgebraicSeries.Guess
open Euler Euler.Net Focal.Exact Scalar Machine Filter

def Failure (g : Isolates.Graph) (e n : ℕ) :=
  ∃ i j a, g e i j a ∧ ((n:ℝ)+1) * ((n:ℝ)+1)^(i+j) < ‖vector a‖

variable {g : Isolates.Graph} {A : Index → Pt} {e n : ℕ}

theorem failure_iff (h : Coefficients g e A) : Failure g e n ↔ ¬Good A n := by
  constructor
  · rintro ⟨i,j,a,hg,ha⟩ hh
    rw [h.exactCoeff i j a hg] at ha
    exact not_lt.mpr (hh (i,j)) ha
  intro hn
  unfold Good at hn
  push Not at hn
  obtain ⟨⟨i,j⟩,hi⟩ := hn
  obtain ⟨a,ha⟩ := h.get i j
  exact ⟨i,j,a,ha,by rw [h.exactCoeff i j a ha];exact hi⟩

private theorem test_re {α : Type} [Primcodable α] {n i j : α → ℕ} {a : α → Isolates.Coeff}
    (hn : Primrec n) (hi : Primrec i) (hj : Primrec j) (ha : Primrec a) :
    REPred (fun z => ((n z:ℝ)+1)*((n z:ℝ)+1)^(i z+j z) < ‖vector (a z)‖) := by
  have hn' := (Known.nat algebraicNames hn).add (Known.one _)
  have hb := hn'.mul (hn'.pow (Primrec.nat_add.comp hi hj))
  have hl := Known.code algebraicNames (Primrec.fst.comp ha)
  have hr := Known.code algebraicNames (Primrec.snd.comp ha)
  have h₁ := either (hb.lt_re hl) (hb.lt_re hl.neg)
  have h₂ := either (hb.lt_re hr) (hb.lt_re hr.neg)
  apply (either h₁ h₂).of_eq
  intro z
  rw [norm_point,lt_max_iff,lt_abs,lt_abs]
  rfl

theorem failure_re (hg : Isolates.Enumerable g) :
    REPred (fun z : ℕ × ℕ => Failure g z.1 z.2) := by
  unfold Failure
  apply enum_exists
  apply enum_exists
  apply enum_exists
  have hz := Primrec.fst (α := ((ℕ × ℕ) × ℕ) × ℕ) (β := Isolates.Coeff)
  have ht := Primrec.fst.comp hz
  have hq := Primrec.fst.comp ht
  have he := Primrec.fst.comp hq
  have hn := Primrec.snd.comp hq
  have hi := Primrec.snd.comp ht
  have hj := Primrec.snd.comp hz
  unfold Isolates.Enumerable at hg
  have hc := Euler.pre hg (he.pair (hi.pair (hj.pair .snd)))
  exact both hc (test_re hn hi hj .snd)

def guess (b : ℕ × ℕ → ℕ) (e : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun t n => if BoundedTrace (b (e,n)) t then n+1 else n)

theorem guess_pr {b : ℕ × ℕ → ℕ} (hb : Primrec b) : Primrec₂ (guess b) := by
  let step (x : ℕ) (p : ℕ × ℕ) := if BoundedTrace (b (x,p.2)) p.1 then p.2+1 else p.2
  suffices h : Primrec₂ step from Primrec.nat_rec (.const 0) h
  exact Primrec.ite
    (boundedTrace_primrecRel.comp (hb.comp (Primrec.fst.pair (Primrec.snd.comp .snd)))
      (Primrec.fst.comp .snd))
    (Primrec.succ.comp (Primrec.snd.comp .snd)) (Primrec.snd.comp .snd)

private theorem settles (b : ℕ × ℕ → ℕ) (e N : ℕ) (hN : ¬Predicate (b (e,N))) :
    ∃ m, ¬Predicate (b (e,m)) ∧ ∀ᶠ t in atTop, guess b e t = m := by
  have step (t : ℕ) : guess b e (t+1) =
      if BoundedTrace (b (e,guess b e t)) t then guess b e t + 1 else guess b e t := rfl
  have hm : Monotone (guess b e) := monotone_nat_of_le_succ fun t => by
    rw [step]
    split <;> omega
  have hb (t : ℕ) : guess b e t ≤ N := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      rw [step]
      split
      · rename_i hh
        exact Nat.succ_le_iff.mpr (lt_of_le_of_ne ih (fun he =>
          hN (boundedTrace_sound (he ▸ hh))))
      · exact ih
  have hmax : ∃ t, ∀ s, guess b e s ≤ guess b e t := by
    by_contra! hh
    have hu (k : ℕ) : ∃ t, k ≤ guess b e t := by
      induction k with
      | zero => exact ⟨0,Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨t,ht⟩ := ih
        obtain ⟨s,hs⟩ := hh t
        exact ⟨s,Nat.succ_le_iff.mpr (ht.trans_lt hs)⟩
    obtain ⟨t,ht⟩ := hu (N+1)
    exact Nat.not_succ_le_self _ (ht.trans (hb t))
  obtain ⟨t,ht⟩ := hmax
  have he (s : ℕ) (hs : t ≤ s) := le_antisymm (ht s) (hm hs)
  refine ⟨guess b e t,?_,eventually_atTop.2 ⟨t,he⟩⟩
  intro h
  obtain ⟨u,hu⟩ := (predicate_iff_exists_bound _).mp h
  have hp := ht (max t u+1)
  rw [step,he _ (le_max_left t u),ite_eq_left (boundedTrace_mono (le_max_right t u) hu)] at hp
  exact Nat.not_succ_le_self _ hp

theorem search (hg : Isolates.Enumerable g) :
    ∃ q : ℕ → ℕ → ℕ, Primrec₂ q ∧
      ∀ {e A F}, Untailed g e A F → ∃ n, Good A n ∧ ∀ᶠ t in atTop, q e t = n := by
  obtain ⟨b,hb,he⟩ := bounded_matrix (failure_re hg)
  refine ⟨guess b,guess_pr hb,?_⟩
  intro e A F h
  have hiff (n : ℕ) : ¬Predicate (b (e,n)) ↔ Good A n := by
    rw [← he,failure_iff h.toCoefficients,not_not]
  obtain ⟨N,hN⟩ := h.exists_good
  obtain ⟨n,hn,hs⟩ := settles b e N ((hiff N).mpr hN)
  exact ⟨n,(hiff n).mp hn,hs⟩

end Plane.AlgebraicSeries.Guess
