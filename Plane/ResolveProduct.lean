import Plane.BlowupJetTests

/-! # Finite products of named algebraic numbers -/
noncomputable section
namespace Plane.Focal.Exact.Known
open Finset
variable {D : Exact} {α β : Type} [Primcodable α] [Primcodable β]

theorem product {N : α → ℕ} {f : α → ℕ → ℝ} (hN : Primrec N)
    (hf : D.Known (fun x : α × ℕ => f x.1 x.2)) :
    D.Known (fun i => ∏ k ∈ range (N i), f i k) := by
  obtain ⟨g,hg,he⟩ := hf
  obtain ⟨z,hz⟩ := D.rat 1
  refine ⟨_,Computable.nat_rec (h := fun i p => D.mul p.2 (g (i,p.1)))
    hN.to_comp (.const z) (D.mul_comp.comp (Computable.snd.comp .snd)
      (hg.comp (Computable.fst.pair (Computable.fst.comp .snd)))),fun i => ?_⟩
  dsimp only
  generalize N i = n
  induction n with
  | zero => simpa using hz
  | succ n ih => simp only [D.mul_spec,he,ih,prod_range_succ]

theorem listProd (d : β) {w : α → List β} {f : α → β → ℝ} (hw : Primrec w)
    (hf : D.Known (fun x : α × β => f x.1 x.2)) :
    D.Known (fun i => ((w i).map (f i)).prod) := by
  have hh := product (D := D) (f := fun i j => f i ((w i).getD j d))
    (Primrec.list_length.comp hw) (hf.comp
      (Primrec.fst.pair ((Primrec.list_getD d).comp (hw.comp .fst) .snd)))
  convert hh using 1
  funext i
  conv_lhs => rw [← List.ofFn_getElem (xs := w i),List.map_ofFn,List.prod_ofFn]
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro j _
  simp [List.getD_eq_getElem?_getD,j.isLt]

theorem ne_re {f g : α → ℝ} (hf : algebraicNames.Known f) (hg : algebraicNames.Known g) :
    REPred (fun i => f i ≠ g i) :=
  (Euler.either (hf.lt_re hg) (hg.lt_re hf)).of_eq fun _ => ne_iff_lt_or_gt.symm

end Plane.Focal.Exact.Known
