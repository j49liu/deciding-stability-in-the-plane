import Plane.ChainIdeal

/-! # Effective evaluation with a varying input environment -/
noncomputable section
namespace Plane.Chain
open Finset
open Focal.Exact (Known algebraicNames)

variable {α : Type} [Primcodable α] {e : α → ℕ} {p : α → Poly} {w : α → Word}
  {v : α → ℕ → ℝ}

theorem product_family_known {n : α → ℕ} (hn : Primrec n)
    (hv : algebraicNames.Known (fun x : α × ℕ => v x.1 x.2)) :
    algebraicNames.Known (fun a => ∏ j ∈ range (n a), v a j) := by
  obtain ⟨g,hg,he⟩ := hv
  obtain ⟨z,hz⟩ := algebraicNames.rat 1
  refine ⟨_,Computable.nat_rec (h := fun a p => algebraicNames.mul p.2 (g (a,p.1)))
    hn.to_comp (.const z) (algebraicNames.mul_comp.comp (Computable.snd.comp .snd)
      (hg.comp (Computable.fst.pair (Computable.fst.comp .snd)))),fun a => ?_⟩
  dsimp only
  generalize n a = m
  induction m with
  | zero => simpa using hz
  | succ m ih => simp only [algebraicNames.mul_spec,he,ih,prod_range_succ]

theorem word_family_known (hw : Primrec w)
    (hv : algebraicNames.Known (fun x : α × ℕ => v x.1 x.2)) :
    algebraicNames.Known (fun a => word (v a) (w a)) := by
  have h := product_family_known (n := fun a => (w a).length)
    (v := fun a j => v a ((w a).getD j 0)) (Primrec.list_length.comp hw)
    (hv.comp (Primrec.fst.pair ((Primrec.list_getD 0).comp (hw.comp .fst) .snd)))
  convert h using 1
  funext a
  unfold word
  conv_lhs => rw [← List.ofFn_getElem (xs := w a),List.map_ofFn,List.prod_ofFn]
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro j _
  simp [List.getD_eq_getElem?_getD,j.isLt]

theorem value_family_known (hp : Primrec p)
    (hv : algebraicNames.Known (fun a : α × ℕ => v a.1 a.2)) :
    algebraicNames.Known (fun a => value (v a) (p a)) := by
  apply Known.list [] (f := fun a => word (v a)) hp
  exact word_family_known (v := fun a : α × Word => v a.1) .snd
    (hv.comp ((Primrec.fst.comp .fst).pair .snd))

theorem env_known (he : Primrec e) (hp : Primrec p)
    (hv : algebraicNames.Known (fun a : α × ℕ => v a.1 a.2)) :
    algebraicNames.Known (fun a => value (env (e a) (v a)) (p a)) := by
  apply value_family_known hp
  have he' := he.comp (Primrec.fst (α := α) (β := ℕ))
  have hl := Primrec.list_length.comp (Primrec.fst.comp (get_pr.comp he'))
  exact Known.ite (Primrec.nat_lt.comp .snd hl) hv (initial_known he' .snd)

end Plane.Chain
