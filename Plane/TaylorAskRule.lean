import Plane.TaylorAskTree
import Plane.TaylorSignPull

/-! # Finite evidence for each side of a Taylor query -/
noncomputable section
namespace Plane.Resolve.Arm.Ask.Taylor
open Euler Euler.Net AlgebraicSeries BlowupJet Filter Topology
open Foliate.TaylorSign (Query Represents)
open Jump (Semi FiniteUse)

variable {α : Type} [Primcodable α] {n r m : α → ℕ} {p : α → Code}
    {Y : ℕ → Code → Prop} {ans : Bool} {L : Code → Prop}

theorem follow_re (hy : REPred (fun z : ℕ × Code => Y z.1 z.2))
    (hn : Primrec n) (hp : Primrec p) (s : Bool) (hr : Primrec r) :
    REPred (fun a => follow (Y (n a)) (p a) s (r a)) := by
  have hb (b : Bool) := both
    (Euler.pre Route.good_re ((Primrec.const s).pair ((Primrec.const b).pair hr)))
    (Euler.pre hy (hn.pair ((Foliate.TaylorLevel.descend_pr (Primrec.fst.comp hp) s hr b).pair
      (Foliate.TaylorSign.shift_pr (Primrec.snd.comp hp) s hr))))
  apply (either (hb false) (hb true)).of_eq
  intro i
  simp [follow,Foliate.TaylorLevel.visit]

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

theorem extend_semi (hl : Semi L) (hy : REPred (fun z : ℕ × Code => Y z.1 z.2)) :
    Semi (fun z : ℕ × Code => extend ans L (Y z.1) z.2) := by
  apply Semi.either (hl.pre .snd)
  apply Semi.of_re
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

theorem follow_finite (p : Code) (s : Bool) (r : ℕ) :
    FiniteUse (fun Y => follow Y p s r) := by
  unfold follow Foliate.TaylorLevel.visit
  exact FiniteUse.exists fun _ => (FiniteUse.const _).both (FiniteUse.use _)

theorem extend_finite (ans : Bool) (L : Code → Prop) (p : Code) :
    FiniteUse (fun Y => extend ans L Y p) := by
  unfold extend
  apply FiniteUse.either (FiniteUse.const _)
  apply FiniteUse.exists
  intro m
  apply FiniteUse.both (FiniteUse.const _)
  cases ans
  · simp only [Bool.false_eq_true,ite_false,allSides]
    apply FiniteUse.exists
    intro t
    apply FiniteUse.both (FiniteUse.const _)
    apply FiniteUse.both (follow_finite p true Foliate.origin)
    apply FiniteUse.exists
    intro w
    exact (FiniteUse.const _).both (FiniteUse.all (fun _ => follow_finite _ _ _) _)
  simp only [ite_true]
  exact FiniteUse.exists fun _ => FiniteUse.exists fun _ => follow_finite _ _ _

def result (ans : Bool) (L : Code → Prop) (z : ℕ × Query) :=
  ∃ n, run ans L n ((z.1,none),z.2)

theorem result_semi (ans : Bool) (hl : Semi L) : Semi (result ans L) := by
  have hh := Jump.iterate hl (extend_finite ans L) (fun {_} => extend_semi hl)
  apply Semi.exists
  exact hh.pre (Primrec.snd.pair (((Primrec.fst.comp .fst).pair (.const none)).pair
    (Primrec.snd.comp .fst)))

theorem result_iff {e A F Q P} (hl : Correct ans L) (he : Coefficients machine e A)
    (hf : Expansion A F) (hn : A ≠ 0) (hq : Represents Q P) :
    result ans L (e,Q) ↔ (ans = true ↔ ∃ᶠ z in 𝓝[≠] (0:Pt), F z = 0 ∧ P z) := by
  have hp : State (e,none) A F P Q := ⟨he,hf,hq⟩
  have ht : Pullable := fun h => h.pull
  have hm : ¬ Miss none F P ↔ ∃ᶠ z in 𝓝[≠] (0:Pt), F z = 0 ∧ P z := by
    unfold Filter.Frequently Miss
    rw [eventually_nhdsWithin_iff]
    simp only [Off,Set.mem_compl_iff,Set.mem_singleton_iff,not_and]
  rw [← hm]
  constructor
  · rintro ⟨n,hc⟩
    exact hp.sound ht hl hc
  intro ha
  by_cases hz : F 0 = 0
  · obtain ⟨m,n,ho,hs⟩ := resolve hf hn
    exact ⟨n+1,hp.complete ht hl (.inr ⟨hz,m,ho,hs⟩) ha⟩
  exact ⟨0,hp.complete ht hl (.inl hz) ha⟩

end Plane.Resolve.Arm.Ask.Taylor
