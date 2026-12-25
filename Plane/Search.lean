import Rates.Oracle
import Plane.Index

/-! # Decision under a promise and oracle postprocessing -/
namespace Plane.Search
open Rates Scalar Classical

private theorem dom (p : Prop) : (Part.assert p fun _ => Part.some ()).Dom ↔ p := by
  simp [Part.dom_iff_mem,Part.mem_assert_iff]

def DecidesOn (D P : ℕ → Prop) :=
  ∃ k : ℕ → Part ℕ, Partrec k ∧ ∀ e, D e → bit P e ∈ k e

def Relative (P Q : ℕ → Prop) :=
  Algorithm (fun _ : Unit => bit Q) (fun _ => bit P)

/-- Simultaneous acceptance and rejection searches. Either output may win
outside the promise, and the computation may also diverge there. -/
theorem race {D P X Y : ℕ → Prop} (hx : REPred X) (hy : REPred Y)
    (he : ∀ e, D e → ((X e ↔ P e) ∧ (Y e ↔ ¬P e))) : DecidesOn D P := by
  unfold REPred at hx hy
  obtain ⟨k,hk,hs⟩ := Partrec.merge' (hx.map (Computable.const (1:ℕ)).to₂)
    (hy.map (Computable.const (0:ℕ)).to₂)
  refine ⟨k,hk,fun e h => ?_⟩
  have ha := hs e
  simp [dom,Part.mem_map_iff,Part.mem_assert_iff,Part.mem_some_iff,(he e h).1,(he e h).2] at ha
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp (show (k e).Dom from ha.2.mpr (Classical.em _))
  have hv' := ha.1 v hv
  rcases hv' with ⟨hp,rfl⟩ | ⟨hp,rfl⟩ <;> simpa [bit,hp] using hv

theorem branch {P Q R : ℕ → Prop} (hp : ComputablePred P) (hq : REPred Q) (hr : REPred R) :
    REPred fun e => if P e then Q e else R e := by
  unfold REPred at *
  apply (Partrec.cond hp.decide hq hr).dom_re.of_eq
  intro e
  by_cases h : P e <;> simp [h,dom]

theorem reject_oracle {P Q : ℕ → Prop} (h : DecidesOn (fun e => ¬Q e) P)
    (he : ∀ e, Q e → ¬P e) : Relative P Q := by
  obtain ⟨k,hk,hs⟩ := h
  have hp : ComputablePred (fun x : ℕ × ℕ => x.2 = 1) :=
    PrimrecPred.computablePred (Primrec.eq.comp .snd (.const 1))
  have hpost := Partrec.cond hp.decide (Computable.const (0:ℕ)).partrec (hk.comp Computable.fst)
  refine (Algorithm.id.pair Algorithm.query).finish hpost ?_
  intro _ e
  by_cases hh : Q e
  · simp [bit,hh,he e hh]
  · simpa [bit,hh] using hs e hh

/-- Two oracle calls and a finite Boolean computation. -/
theorem two_calls {P Q C : ℕ → Prop} (hc : ComputablePred C) {neg : ℕ → ℕ}
    (hn : Computable neg) (he : ∀ e, Q e ↔ C e ∧ ¬ (P e ∨ P (neg e))) :
    Relative Q P := by
  let O : Unit → ℕ → ℕ := fun _ => bit P
  have hh : Algorithm O (fun _ e => (bit C e,bit P e,bit P (neg e))) :=
    (Algorithm.base ((bit_computable _).mpr hc)).pair
      (Algorithm.query.pair (Algorithm.query.comp (.base hn)))
  let post : ℕ × ℕ × ℕ → ℕ := fun x => x.1 * ((1 - x.2.1) * (1 - x.2.2))
  have hr : Primrec post := Primrec.nat_mul.comp .fst (Primrec.nat_mul.comp
    (Primrec.nat_sub.comp (.const 1) (Primrec.fst.comp .snd))
    (Primrec.nat_sub.comp (.const 1) (Primrec.snd.comp .snd)))
  apply (hh.map hr).of_eq
  intro _ x
  by_cases h : C x <;> by_cases h' : P x <;> by_cases h'' : P (neg x) <;>
    simp [bit,he,post,h,h',h'']

end Plane.Search
