import Plane.ChainGrid
import Plane.ChainRE

/-! # Uniform enumeration of exact coefficients from finite chain data -/
noncomputable section
namespace Plane.Chain
open AlgebraicSeries Euler Focal.Exact
open Isolates (Coeff atIndex at_pr)

theorem valid_re {α : Type} [Primcodable α] {e n T : α → ℕ}
    (he : Primrec e) (hn : Primrec n) (ht : Primrec T) (k : Fin 2) :
    REPred (fun a => Valid (e a) (n a) (T a) k) := by
  unfold Valid
  apply enum_all (Primrec.succ.comp hn)
  apply (sample_known (he.comp .fst) .snd k (hn.comp .fst)).eq_re
  apply (Known.nat algebraicNames (Taylor.factorial_pr.comp (hn.comp .fst))).mul
  apply Known.sum (Primrec.succ.comp (hn.comp .fst))
  have h := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have hv := at_pr.comp ((ht.comp h).pair ((hn.comp h).pair .snd))
  apply ((Known.nat algebraicNames (Primrec.snd.comp .fst)).pow .snd).mul
  fin_cases k
  · exact Known.code _ (Primrec.fst.comp hv)
  · exact Known.code _ (Primrec.snd.comp hv)

theorem graph_re : Isolates.Enumerable graph := by
  unfold Isolates.Enumerable graph
  apply enum_exists
  have h := Primrec.fst (α := ℕ × ℕ × ℕ × Coeff) (β := ℕ)
  have he := Primrec.fst.comp h
  have hd := Primrec.snd.comp h
  have hi := Primrec.fst.comp hd
  have hj := Primrec.fst.comp (Primrec.snd.comp hd)
  have ha := Primrec.snd.comp (Primrec.snd.comp hd)
  have hn := Primrec.nat_add.comp hi hj
  have hx := at_pr.comp (Primrec.snd.pair (hn.pair hj))
  exact both (Primrec.eq.comp hx ha).computablePred.to_re
    (both (valid_re he hn .snd 0) (valid_re he hn .snd 1))

end Plane.Chain
