import Plane.ArmClause
import Plane.ArmTerms
import Plane.ArmQueryBase

/-! # The finite sign query computed from a chain, slope and order -/
noncomputable section
namespace Plane.Chain.Arm

def code (e s m : ℕ) := query (jetTerm e s) (matrixTerm e s) m

variable {α : Type} [Primcodable α] {e s n m : α → ℕ}

theorem jet_pr (he : Primrec e) (hs : Primrec s) (hn : Primrec n) (k : Fin 2) :
    Primrec (fun a => jetTerm (e a) (s a) (n a) k) :=
  steps_pr he hs (field_pr he k) hn

theorem matrix_pr (he : Primrec e) (hs : Primrec s) (hn : Primrec n) (k : Fin 2) :
    Primrec (fun a => matrixTerm (e a) (s a) (n a) k) :=
  Primrec.list_append.comp
    (times_pr.comp (dx_pr he (jet_pr he hs hn k)) (jet_pr he hs (Primrec.succ.comp hn) 0))
    (times_pr.comp (dy_pr he (jet_pr he hs hn k)) (jet_pr he hs (Primrec.succ.comp hn) 1))

theorem equality_pr {p : α → Pair} (hp : ∀ k, Primrec (fun a => p a k)) :
    Primrec (fun a => equality (p a)) :=
  Primrec.list_cons.comp ((hp 0).pair (.const false))
    (Primrec.list_cons.comp ((hp 1).pair (.const false)) (.const []))

theorem clause_pr (he : Primrec e) (hs : Primrec s) (hn : Primrec n) :
    Primrec (fun a => clause (jetTerm (e a) (s a)) (matrixTerm (e a) (s a)) (n a)) := by
  have hu := Primrec.succ.comp hn
  have hj := jet_pr he hs hu
  have hl := Primrec.list_flatMap
    (g := fun a j => equality (jetTerm (e a) (s a) j)) (Primrec.list_range.comp hu)
    (equality_pr (p := fun z : α × ℕ => jetTerm (e z.1) (s z.1) z.2)
      (jet_pr (he.comp .fst) (hs.comp .fst) .snd)).to₂
  have ha := equality_pr (p := fun a => matrixTerm (e a) (s a) (n a)) (matrix_pr he hs hn)
  have hm := Primrec.list_append.comp (times_pr.comp (hj 0) (hj 0)) (times_pr.comp (hj 1) (hj 1))
  have hr := Primrec.list_append.comp (times_pr.comp (.const [[0]]) (hj 0))
    (times_pr.comp (.const [[1]]) (hj 1))
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp hl ha)
      (Primrec.list_cons.comp (hm.pair (.const true)) (.const [])))
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hu (.const 2)) (.const 1))
      (.const []) (Primrec.list_cons.comp (hr.pair (.const true)) (.const [])))

theorem code_pr (he : Primrec e) (hs : Primrec s) (hm : Primrec m) :
    Primrec (fun a => code (e a) (s a) (m a)) :=
  Primrec.list_map (g := fun a => clause (jetTerm (e a) (s a)) (matrixTerm (e a) (s a)))
    (Primrec.list_range.comp hm) (clause_pr (he.comp .fst) (hs.comp .fst) .snd).to₂

end Plane.Chain.Arm
