import Plane.Chain

/-!
# Effective differentiation and evaluation in a finite chain

Word differentiation uses list recursion, with the suffix and its
derivative both available in the product rule. Only evaluation of
the resulting polynomial requires algebraic arithmetic.
-/
noncomputable section
namespace Plane.Chain
open Finset
open Focal.Exact (Known algebraicNames)

variable {α : Type} [Primcodable α] {e s i n : α → ℕ} {w : α → Word} {p : α → Poly}

theorem get_pr : Primrec get := Primrec.option_getD.comp .decode (.const _)

theorem row_pr (he : Primrec e) (hi : Primrec i) :
    Primrec (fun a => row (e a) (i a)) := by
  have hr := Primrec.fst.comp (get_pr.comp he)
  simp only [row,List.getD_eq_getElem?_getD]
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp hr hi)
    ((Primrec.nat_sub.comp hi (Primrec.list_length.comp hr)).pair (.const ([],[])))

theorem field_pr (he : Primrec e) (k : Fin 2) : Primrec (fun a => field (e a) k) := by
  have ht := Primrec.snd.comp (get_pr.comp he)
  fin_cases k
  · exact Primrec.fst.comp ht
  · exact Primrec.snd.comp ht

theorem along_pr (he : Primrec e) (hs : Primrec s) (hi : Primrec i) :
    Primrec (fun a => along (e a) (s a) (i a)) := by
  have hr := Primrec.snd.comp (row_pr he hi)
  have hv : Primrec (fun a => List.replicate (s a) (row (e a) (i a)).2.2) := by
    apply (Primrec.list_map (g := fun a _ => (row (e a) (i a)).2.2)
      (Primrec.list_range.comp hs) ((Primrec.snd.comp hr).comp .fst).to₂).of_eq
    intro a
    rw [List.map_const',List.length_range]
  exact Primrec.list_append.comp (Primrec.fst.comp hr) (Primrec.list_flatten.comp hv)

private def rule (e s : ℕ) (t : ℕ × Word × Poly) :=
  ((along e s t.1).map (fun m => m ++ t.2.1)) ++ (t.2.2.map (t.1 :: ·))

private theorem rule_pr (he : Primrec e) (hs : Primrec s) :
    Primrec₂ (fun a => rule (e a) (s a)) := by
  have h := Primrec.snd (α := α) (β := ℕ × Word × Poly)
  have hi := Primrec.fst.comp h
  have ht := Primrec.snd.comp h
  have hd := along_pr (he.comp .fst) (hs.comp .fst) hi
  apply Primrec.list_append.comp
  · exact Primrec.list_map (g := fun a m => m ++ a.2.2.1) hd
      (Primrec.list_append.comp .snd ((Primrec.fst.comp ht).comp .fst)).to₂
  · exact Primrec.list_map (g := fun a m => a.2.1 :: m) (Primrec.snd.comp ht)
      (Primrec.list_cons.comp (hi.comp .fst) .snd).to₂

theorem termDiff_pr (he : Primrec e) (hs : Primrec s) (hw : Primrec w) :
    Primrec (fun a => termDiff (along (e a) (s a)) (w a)) := by
  apply (Primrec.list_rec hw (.const []) (rule_pr he hs)).of_eq
  intro a
  induction w a with
  | nil => rfl
  | cons i l ih =>
    rw [termDiff]
    dsimp only at ih ⊢
    rw [ih]
    rfl

theorem diff_pr (he : Primrec e) (hs : Primrec s) (hp : Primrec p) :
    Primrec (fun a => diff (along (e a) (s a)) (p a)) :=
  Primrec.list_flatMap (g := fun a => termDiff (along (e a) (s a))) hp
    (termDiff_pr (he.comp .fst) (hs.comp .fst) .snd).to₂

theorem steps_pr (he : Primrec e) (hs : Primrec s) (hp : Primrec p) (hn : Primrec n) :
    Primrec (fun a => steps (e a) (s a) (p a) (n a)) :=
  Primrec.nat_iterate (h := fun a => diff (along (e a) (s a))) hn hp
    (diff_pr (he.comp .fst) (hs.comp .fst) .snd).to₂

theorem initial_known (he : Primrec e) (hi : Primrec i) :
    algebraicNames.Known (fun a => initial (e a) (i a)) :=
  Known.code _ (Primrec.fst.comp (row_pr he hi))

private theorem product_known {f : α → ℕ → ℝ} (hn : Primrec n)
    (hf : algebraicNames.Known (fun x : α × ℕ => f x.1 x.2)) :
    algebraicNames.Known (fun a => ∏ j ∈ range (n a), f a j) := by
  obtain ⟨g,hg,he⟩ := hf
  obtain ⟨z,hz⟩ := algebraicNames.rat 1
  refine ⟨_,Computable.nat_rec (h := fun a p => algebraicNames.mul p.2 (g (a,p.1)))
    hn.to_comp (.const z) (algebraicNames.mul_comp.comp (Computable.snd.comp .snd)
      (hg.comp (Computable.fst.pair (Computable.fst.comp .snd)))),fun a => ?_⟩
  dsimp only
  generalize n a = m
  induction m with
  | zero => simpa using hz
  | succ m ih => simp only [algebraicNames.mul_spec,he,ih,prod_range_succ]

theorem word_known (he : Primrec e) (hw : Primrec w) :
    algebraicNames.Known (fun a => word (initial (e a)) (w a)) := by
  have h := product_known (n := fun a => (w a).length)
    (f := fun a j => initial (e a) ((w a).getD j 0)) (Primrec.list_length.comp hw)
    (initial_known (he.comp .fst) ((Primrec.list_getD 0).comp (hw.comp .fst) .snd))
  convert h using 1
  funext a
  unfold word
  conv_lhs => rw [← List.ofFn_getElem (xs := w a),List.map_ofFn,List.prod_ofFn]
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro j _
  simp [List.getD_eq_getElem?_getD,j.isLt]

theorem value_known (he : Primrec e) (hp : Primrec p) :
    algebraicNames.Known (fun a => value (initial (e a)) (p a)) :=
  Known.list [] (f := fun a => word (initial (e a))) hp (word_known (he.comp .fst) .snd)

theorem sample_known (he : Primrec e) (hs : Primrec s) (k : Fin 2) (hn : Primrec n) :
    algebraicNames.Known (fun a => sample (e a) (s a) k (n a)) :=
  value_known he (steps_pr he hs (field_pr he k) hn)

end Plane.Chain
