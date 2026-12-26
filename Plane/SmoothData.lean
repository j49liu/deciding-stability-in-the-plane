import Plane.ApproxGrid
import Plane.NetUpper

/-!
# Effective smooth data as input to the finite-time tests

A name may be partial away from the promise. On a valid input every
successful answer to a table query must be correct. The Euler algorithm
only requests the empty word and the two words of length one.
-/
noncomputable section
namespace Plane.Approx.Data
open Euler Euler.Net Scalar.Numeric Metric
open scoped ContDiff

abbrev Answer := ℕ × List QCode

structure Source where
  read : GridQuery → Answer → Prop
  re : REPred (fun p : GridQuery × Answer => read p.1 p.2)

structure Good (s : Source) (e : ℕ) (f : Pt → ℝ) : Prop where
  get : ∀ R w d, 0 < d → ∃ t, s.read (e,R,w,d) t
  accept : ∀ R w d, 0 < d → ∀ t, s.read (e,R,w,d) t →
    Tabulates (mixed w f) R d t.1 t.2

theorem of_uniform {f : ℕ → Pt → ℝ} (h : Uniform f) :
    ∃ s : Source, ∀ e, Good s e (f e) := by
  obtain ⟨M,T,hM,hT,ha⟩ := h
  have hr : REPred (fun p : GridQuery × Answer => (M p.1, T p.1) = p.2) :=
    Partrec.comp (Primrec.eq (α := Answer)).computablePred.to_re
      (((hM.to_comp.pair hT).comp .fst).pair .snd)
  refine ⟨⟨fun q t => (M q,T q) = t,hr⟩,fun e => ⟨fun R w d _ => ⟨_,rfl⟩,?_⟩⟩
  rintro R w d hd t rfl
  exact ha e R w d hd

def caps (s : Source) (w : List Bool) (e R N : ℕ) :=
  ∃ t : Answer, s.read (e,R,w,1) t ∧
    ∀ j < t.2.length, |val (t.2.getD j (natQ 0))| < N

variable {α : Type} [Primcodable α] {e R N d i : α → ℕ}

theorem caps_re (s : Source) (w : List Bool) (he : Primrec e) (hR : Primrec R)
    (hN : Primrec N) : REPred (fun a => caps s w (e a) (R a) (N a)) := by
  unfold caps
  apply enum_exists
  have ht := Primrec.snd.comp (Primrec.snd (α := α) (β := Answer))
  apply both (Euler.pre s.re (((he.comp .fst).pair ((hR.comp .fst).pair
    ((Primrec.const w).pair (.const 1)))).pair .snd))
  apply enum_all (Primrec.list_length.comp ht)
  have hv := (Primrec.list_getD (natQ 0)).comp (ht.comp .fst) .snd
  exact ((ltQ_pr.comp (absQ_pr.comp hv) (natQ_pr.comp ((hN.comp .fst).comp .fst))).of_eq
    (fun _ => by simp [ltQ_iff])).computablePred.to_re

def small (s : Source) (e R N : ℕ) :=
  caps s [] e R N ∧ caps s [false] e R N ∧ caps s [true] e R N

theorem small_re (s : Source) (he : Primrec e) (hR : Primrec R) (hN : Primrec N) :
    REPred (fun a => small s (e a) (R a) (N a)) :=
  both (caps_re s [] he hR hN) (both (caps_re s [false] he hR hN)
    (caps_re s [true] he hR hN))

variable {s : Source} {k : ℕ} {f : Pt → ℝ}

theorem Good.caps_eventually (h : Good s k f) (R : ℕ) (w : List Bool) :
    ∀ᶠ N in Filter.atTop, caps s w k R N := by
  obtain ⟨t,ht⟩ := h.get R w 1 one_pos
  obtain ⟨b,hb⟩ := ((Set.finite_Iio t.2.length).image
    (fun j => |val (t.2.getD j (natQ 0))|)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt b
  filter_upwards [Filter.eventually_ge_atTop n] with N hN
  exact ⟨t,ht,fun j hj => (hb ⟨j,hj,rfl⟩).trans_lt
    (hn.trans_le (Nat.cast_le.mpr hN))⟩

theorem Good.small_eventually (h : Good s k f) (R : ℕ) :
    ∀ᶠ N in Filter.atTop, small s k R N :=
  (h.caps_eventually R []).and ((h.caps_eventually R [false]).and
    (h.caps_eventually R [true]))

theorem Good.bound (h : Good s k f) {r n : ℕ} {w : List Bool}
    (hc : caps s w k r n) {x : Pt} (hx : ‖x‖ ≤ r) :
    |mixed w f x| ≤ n + (1:ℝ) := by
  obtain ⟨t,ht,hn⟩ := hc
  obtain ⟨⟨j,hj,hj'⟩,hp⟩ := (h.accept r w 1 one_pos t ht).2.2 x hx
  specialize hn j hj
  rw [List.getD_eq_getElem _ _ hj] at hn
  have hu := hp j hj hj'.le
  rw [Nat.cast_one,div_one,abs_sub_comm] at hu
  exact (abs_le.mpr ⟨by linarith [(abs_lt.mp hn).1,(abs_le.mp hu).1],
    by linarith [(abs_lt.mp hn).2,(abs_le.mp hu).2]⟩)

end Plane.Approx.Data
