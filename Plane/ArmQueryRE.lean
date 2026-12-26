import Plane.ArmQueryTree

/-! # Uniform enumeration of both outcomes of a branch query -/

noncomputable section
namespace Plane.Resolve.Arm.Ask
open Euler Euler.Net Chain AlgebraicSeries BlowupJet Filter Topology

variable {α : Type} [Primcodable α] {n r m : α → ℕ} {p : α → Code}
    {Y : ℕ → Code → Prop} {ans : Bool} {L : Code → Prop}

theorem follow_re (hy : REPred (fun z : ℕ × Code => Y z.1 z.2))
    (hn : Primrec n) (hp : Primrec p) (s : Bool) (hr : Primrec r) :
    REPred (fun a => follow (Y (n a)) (p a) s (r a)) := by
  have hb (b : Bool) := both
    (Euler.pre Route.good_re ((Primrec.const s).pair ((Primrec.const b).pair hr)))
    (Euler.pre hy (hn.pair ((descend_pr (Primrec.fst.comp hp) s hr b).pair
      (Query.shift_pr.comp (Primrec.snd.comp hp)))))
  apply (either (hb false) (hb true)).of_eq
  intro i
  simp [follow,visit]

theorem allSides_re (hy : REPred (fun z : ℕ × Code => Y z.1 z.2))
    (hn : Primrec n) (hp : Primrec p) (hm : Primrec m) :
    REPred (fun a => allSides (Y (n a)) (p a) (m a)) := by
  apply enum_exists
  apply both (table_re machine_re (Primrec.fst.comp (Primrec.fst.comp (hp.comp .fst)))
    (hm.comp .fst) .snd)
  apply both (follow_re hy (hn.comp .fst) (hp.comp .fst) true (.const Foliate.origin))
  apply enum_exists
  apply both (cover_re (hm.comp (Primrec.fst.comp .fst)) (Primrec.snd.comp .fst) .snd false)
  apply enum_all (Primrec.list_length.comp .snd)
  have hx := Primrec.fst.comp (Primrec.fst (α := (α × ℕ) × Candidates) (β := ℕ))
  have hi := (Primrec.list_getD (0,0)).comp
    (Primrec.snd.comp (Primrec.fst (α := (α × ℕ) × Candidates) (β := ℕ))) .snd
  exact follow_re hy (hn.comp (Primrec.fst.comp hx)) (hp.comp (Primrec.fst.comp hx))
    false (Primrec.fst.comp hi)

theorem extend_re (hl : REPred L) (hy : REPred (fun z : ℕ × Code => Y z.1 z.2)) :
    REPred (fun z : ℕ × Code => extend ans L (Y z.1) z.2) := by
  apply either (Euler.pre hl .snd)
  apply enum_exists
  have hp := Primrec.snd.comp (Primrec.fst (α := ℕ × Code) (β := ℕ))
  have hn := Primrec.fst.comp (Primrec.fst (α := ℕ × Code) (β := ℕ))
  apply both (Euler.pre orderAt_re ((Primrec.fst.comp (Primrec.fst.comp hp)).pair
    ((Primrec.const (false,false,0)).pair .snd)))
  cases ans
  · exact allSides_re hy hn hp .snd
  · have hh (s : Bool) : REPred (fun z : (ℕ × Code) × ℕ =>
        ∃ r, follow (Y z.1.1) z.1.2 s r) :=
      enum_exists (follow_re hy (hn.comp .fst) (hp.comp .fst) s .snd)
    apply (either (hh false) (hh true)).of_eq
    intro z
    simp

def result (ans : Bool) (L : Code → Prop) (z : ℕ × Query) :=
  ∃ n, run ans L n (start z.1,z.2)

theorem result_re (ans : Bool) (hl : REPred L) : REPred (result ans L) := by
  have hh := Foliate.iterate_re hl (T := extend ans L) (fun {_} => extend_re hl)
  have hs : Primrec start := (compile_pr Chain.graph_re).pair (Primrec.id.pair (.const none))
  exact enum_exists (Euler.pre hh
    (Primrec.snd.pair ((hs.comp (Primrec.fst.comp .fst)).pair (Primrec.snd.comp .fst))))

theorem result_iff (hl : Correct ans L) {e : ℕ} {v : ℕ → Pt → ℝ} {F : GermMap}
    (h : Chain.System e v)
    (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, F z k = value (fun i => v i z) (field e k))
    (hn : ¬ F =ᶠ[𝓝 0] 0) (Q : Query) :
    result ans L (e,Q) ↔ (ans = true ↔ Q.accumulates v F) := by
  have hh : Represents e F := ⟨v,h,he⟩
  obtain ⟨A,hA,hf⟩ := hh.coefficients
  have hp : State (start e) A F v :=
    ⟨(BlowupJet.recode Chain.graph_re).mpr hA,hf,h,F,he,.start _⟩
  rw [← miss_root Q]
  constructor
  · rintro ⟨n,hc⟩
    exact hp.sound hl hc
  intro ha
  by_cases hz : F 0 = 0
  · have hne : A ≠ 0 := by
      rintro rfl
      exact hn (zero_expansion.mp hf)
    obtain ⟨m,n,ho,hs⟩ := resolve hf hne
    exact ⟨n+1,hp.complete hl (.inr ⟨hz,m,ho,hs⟩) ha⟩
  exact ⟨0,hp.complete hl (.inl hz) ha⟩

end Plane.Resolve.Arm.Ask
