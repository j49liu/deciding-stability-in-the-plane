import Plane.FoliateMove

/-! # Enumerating the signed chart transitions -/
noncomputable section
namespace Plane.Foliate
open Euler BlowupJet Encodable
open Eigen (Input ChildInput)
open Focal.Exact (algebraicNames Known)

variable {α : Type} [Primcodable α] {Y : ℕ → State → Prop}

private theorem xor_pr {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun p => xor (f p) (g p)) := by
  apply (Primrec.cond hf (Primrec.not.comp hg) hg).of_eq
  intro p
  cases f p <;> cases g p <;> rfl

theorem turn_pr {r : α → Bool} {m : α → ℕ} (hr : Primrec r) (hm : Primrec m) (s u : Bool) :
    Primrec (fun x => turn (r x) s u (m x)) :=
  xor_pr (xor_pr hr (.const s)) (Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.succ.comp hm) (.const 2)) (.const 0))
    (.const false) (.const u))

theorem retained_pr {i j : α → Bool} (hi : Primrec i) (hj : Primrec j) (s u : Bool) :
    Primrec (fun x => retained (i x) (j x) s u) := by
  cases s
  · exact xor_pr hj (.const u)
  · exact xor_pr hi (.const u)

private theorem choose_bit {P : α → Bool → Prop}
    (h : ∀ b, REPred (fun p => P p b)) : REPred (fun p => ∃ b, P p b) := by
  apply (either (h false) (h true)).of_eq
  intro p
  simp

private theorem corner_re (b : Bool) :
    REPred (fun p : ChildInput => b = true ↔ Eigen.Corner p) := by
  have ht := Primrec.snd.comp (Primrec.snd (α := Bool) (β := Bool × ℕ × ℕ))
  have hc := Known.code algebraicNames (Primrec.snd.comp ht)
  have hb (k : Bool) : REPred (fun p : ChildInput => p.1 = k) :=
    (Primrec.eq.comp .fst (.const k)).computablePred.to_re
  cases b
  · apply (either (hb false) (Eigen.ne_re hc (Known.zero _))).of_eq
    rintro ⟨a,t⟩
    cases a <;> simp [Eigen.Corner]
  · simpa [Eigen.Corner] using both (hb true) (hc.eq_re (Known.zero _))

private theorem signed_check_re
    (hy : REPred (fun p : ℕ × State => Y p.1 p.2)) (s u : Bool)
    {e : α → ℕ} {r v : α → Bool} {q : α → ChildInput}
    (he : Primrec e) (hr : Primrec r) (hv : Primrec v) (hq : Primrec q) :
    REPred (fun x => Eigen.check s (fun a => Y (e x) (a,r x,u,v x)) (q x)) := by
  unfold Eigen.check
  apply choose_bit
  intro b
  apply choose_bit
  intro x
  have ht := Primrec.snd.comp (Primrec.snd.comp hq)
  have hn := Eigen.new_re (Primrec.fst.comp ht) (.const x) s
  have hp := (Primrec.const b).pair ((Primrec.const x).pair
    ((Primrec.fst.comp (Primrec.snd.comp hq)).pair ((Eigen.child_pr s).comp hq)))
  have hb := Euler.pre (corner_re b) hq
  exact both hb
    (both hn (Euler.pre hy (he.pair (hp.pair (hr.pair ((Primrec.const u).pair hv))))))

theorem queryChild_re (hy : REPred (fun p : ℕ × State => Y p.1 p.2)) (s u : Bool)
    {e : α → ℕ} {r v : α → Bool} {q : α → ChildInput}
    (he : Primrec e) (hr : Primrec r) (hv : Primrec v) (hq : Primrec q) :
    REPred (fun x => queryChild (Y (e x)) (q x) s u (r x) (v x)) := by
  unfold queryChild
  apply enum_exists
  have hq' := hq.comp (Primrec.fst (α := α) (β := ℕ))
  have h := Primrec.snd.comp (Primrec.snd.comp hq')
  have ho := Euler.pre orderAt_re ((Primrec.fst.comp h).pair
    (((Primrec.const true).pair ((Primrec.const s).pair (Primrec.snd.comp h))).pair .snd))
  exact both ho (signed_check_re hy s u (he.comp .fst)
    (turn_pr (hr.comp .fst) .snd s u) (hv.comp .fst) hq')

theorem visit_re (hy : REPred (fun p : ℕ × State => Y p.1 p.2)) (s u : Bool) :
    REPred (fun p : (ℕ × State) × ℕ => visit (Y p.1.1) p.1.2 s p.2 u) := by
  have h := Primrec.snd.comp (Primrec.fst (α := ℕ × State) (β := ℕ))
  have hb := Primrec.snd.comp h
  have hc := Primrec.snd.comp hb
  exact queryChild_re hy s u (Primrec.fst.comp .fst) (Primrec.fst.comp hb)
    (retained_pr (Primrec.fst.comp hc) (Primrec.snd.comp hc) s u)
    ((request_pr s).comp ((Primrec.fst.comp h).pair .snd))

theorem rootVisit_re (hy : REPred (fun p : ℕ × State => Y p.1 p.2)) (s u : Bool) :
    REPred (fun p : (ℕ × ℕ) × ℕ => visitRoot (Y p.1.1) p.1.2 s p.2 u) :=
  queryChild_re hy s u (Primrec.fst.comp .fst) (.const false) (.const false)
    ((Primrec.const false).pair ((Primrec.const false).pair ((Primrec.snd.comp .fst).pair .snd)))

private theorem move_sign {f : α → Bool} (hf : Primrec f) :
    algebraicNames.Known (fun x => sign (f x)) :=
  Known.ite (Primrec.eq.comp hf (.const true)) (Known.one _).neg (Known.one _)

private theorem allowed_both (s u : Bool) :
    REPred (fun p : State × ℕ => allowed p.1 s p.2 u) ∧
    REPred (fun p : State × ℕ => ¬ allowed p.1 s p.2 u) := by
  have hpos (a b c d : Prop) : (a ∧ (¬ b ∨ c ∨ d)) ↔ a ∧ (b → ¬ c → d) := by tauto
  have hneg (a b c d : Prop) : (¬ a ∨ b ∧ ¬ c ∧ ¬ d) ↔ ¬(a ∧ (b → ¬ c → d)) := by tauto
  have himp (a b : Prop) : (¬ a ∨ b) ↔ (a → b) := by tauto
  have hnimp (a b : Prop) : (a ∧ ¬ b) ↔ ¬(a → b) := by tauto
  have h := Primrec.fst (α := State) (β := ℕ)
  have hb := Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp h)) (.const true)
  have hb₀ := hb.not.computablePred.to_re
  have hb₁ := hb.computablePred.to_re
  have hc := Known.code algebraicNames (Primrec.snd (α := State) (β := ℕ))
  have hv := Primrec.snd.comp (Primrec.snd.comp h)
  have hu := move_sign (Primrec.const (α := State × ℕ) u)
  have hi := (move_sign (Primrec.fst.comp hv)).mul hu
  have hj := (move_sign (Primrec.snd.comp hv)).mul hu
  have h₁ := Eigen.Test.lt _ (Known.zero _) hi
  have h₂ := Eigen.Test.lt _ (Known.zero _) hj
  have h₃ := Eigen.Test.lt _ (Known.zero _) (hj.mul hc)
  have h₄ := Eigen.Test.eq _ hc (Known.zero _)
  cases s
  · exact ⟨(both h₁.1 (either hb₀ (either h₄.1 h₃.1))).of_eq fun _ => hpos _ _ _ _,
      (either h₁.2 (both hb₁ (both h₄.2 h₃.2))).of_eq fun _ => hneg _ _ _ _⟩
  · exact ⟨(either hb₀ h₂.1).of_eq fun _ => himp _ _,
      (both hb₁ h₂.2).of_eq fun _ => hnimp _ _⟩

theorem allowed_re (s u : Bool) :
    REPred (fun p : State × ℕ => allowed p.1 s p.2 u) := (allowed_both s u).1

theorem blocked_re (s u : Bool) :
    REPred (fun p : State × ℕ => ¬ allowed p.1 s p.2 u) := (allowed_both s u).2

end Plane.Foliate
