import Plane.BlowupJetChild

/-!
# Uniform search through finite blow-up trees

One natural-number parameter records a depth or a program index.
A uniform transformation on enumerable sections compiles to a
primitive recursive transformation of indices. Its iterates therefore
give a single enumerable relation on depths and inputs.
-/
noncomputable section
namespace Plane.Foliate
open Euler BlowupJet
open Focal.Exact (algebraicNames Known)
open Encodable

private theorem exists_bit {α : Type} [Primcodable α] {P : α → Bool → Prop}
    (h : ∀ b, REPred (fun p => P p b)) : REPred (fun p => ∃ b, P p b) := by
  apply (either (h false) (h true)).of_eq
  intro p
  simp

theorem check_re {Y : ℕ → Eigen.Input → Prop} (s : Bool)
    (hy : REPred (fun p : ℕ × Eigen.Input => Y p.1 p.2)) :
    REPred (fun p : ℕ × Eigen.ChildInput => Eigen.check s (Y p.1) p.2) := by
  have ht := Primrec.snd.comp (Primrec.snd (α := Bool) (β := Bool × ℕ × ℕ))
  have hc := Known.code algebraicNames (Primrec.snd.comp ht)
  have hb (b : Bool) : REPred (fun p : Eigen.ChildInput => p.1 = b) :=
    (Primrec.eq.comp .fst (.const b)).computablePred.to_re
  have hk (b : Bool) : REPred (fun p => b = true ↔ Eigen.Corner p) := by
    cases b
    · apply (either (hb false) (Eigen.ne_re hc (Known.zero _))).of_eq
      rintro ⟨a,t⟩
      cases a <;> simp [Eigen.Corner]
    · simpa [Eigen.Corner] using both (hb true) (hc.eq_re (Known.zero _))
  unfold Eigen.check
  apply exists_bit
  intro b
  apply exists_bit
  intro x
  have hn := Eigen.new_re (Primrec.fst.comp ht) (.const x) s
  have hp := (Primrec.const b).pair ((Primrec.const x).pair
    ((Primrec.fst.comp .snd).pair (Eigen.child_pr s)))
  have ha := Euler.pre (hk b) (Primrec.snd (α := ℕ))
  have hd := Euler.pre hn (Primrec.snd (α := ℕ))
  have he := Euler.pre hy ((Primrec.fst (α := ℕ) (β := Eigen.ChildInput)).pair (hp.comp .snd))
  exact both ha (both hd he)

variable {D : Type} [Primcodable D]

theorem iterate_re {base : D → Prop} (hb : REPred base)
    {T : (D → Prop) → D → Prop}
    (ht : ∀ {Y : ℕ → D → Prop}, REPred (fun p : ℕ × D => Y p.1 p.2) →
      REPred (fun p : ℕ × D => T (Y p.1) p.2)) :
    REPred (fun p : ℕ × D => (T^[p.1] base) p.2) := by
  cases isEmpty_or_nonempty D with
  | inl hem =>
    apply (Euler.pre hb (Primrec.snd (α := ℕ))).of_eq
    intro p
    exact isEmptyElim p.2
  | inr hn =>
    obtain ⟨d⟩ := hn
    let U (e : ℕ) (x : D) := Rates.Universal.U e (encode x)
    have hu := Euler.pre (P := fun p : ℕ × ℕ => Rates.Universal.U p.1 p.2)
        Rates.Universal.enumerable ((Primrec.fst (α := ℕ) (β := D)).pair (Primrec.encode.comp .snd))
    have compile (Y : ℕ → D → Prop) (hy : REPred (fun p : ℕ × D => Y p.1 p.2)) :
        ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, Y e = U (f e) := by
      have hv := Euler.pre hy ((Primrec.fst (α := ℕ) (β := ℕ)).pair
        (Primrec.option_getD.comp (Primrec.decode.comp .snd) (.const d)))
      have he : Scalar.Enumerable (fun e n => Y e ((decode n).getD d)) := hv
      obtain ⟨f,hf,h⟩ := Rates.Universal.universal he
      exact ⟨f,hf,fun e => funext fun x => propext (by
        simpa only [encodek,Option.getD_some,U] using h e (encode x))⟩
    obtain ⟨b,_,hbase⟩ := compile (fun _ => base) (Euler.pre hb .snd)
    obtain ⟨f,hf,hstep⟩ := compile (fun e => T (U e)) (ht (Y := U) hu)
    have hl (n : ℕ) : T^[n] base = U (f^[n] (b 0)) := by
      induction n with
      | zero => exact hbase 0
      | succ n ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,hstep]
    have hi : Primrec (fun n : ℕ => f^[n] (b 0)) :=
      Primrec.nat_iterate (h := fun _ => f) .id (.const _) (hf.comp₂ .right)
    apply (Euler.pre (P := fun p : ℕ × D => U p.1 p.2) hu ((hi.comp (Primrec.fst (β := D))).pair .snd)).of_eq
    intro p
    rw [hl]

end Plane.Foliate
