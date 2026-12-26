import Plane.CubeTaylorGrid

/-! # Primitive recursive evaluation of rectangular Taylor prefixes -/
noncomputable section
namespace Plane.Pad.Power
open Euler Finset Plane.Jet Scalar.Numeric
variable {n : ℕ} {α : Type} [Primcodable α]

def stored (n u : ℕ) :=
  (@Encodable.decode (VectorCode n) Primcodable.toEncodable u).getD default

theorem stored_pr (n : ℕ) : Primrec (stored n) :=
  Primrec.option_getD.comp .decode (.const _)

theorem store (v : VectorCode n) : ∃ u, stored n u = v := by
  refine ⟨@Encodable.encode (VectorCode n) Primcodable.toEncodable v,?_⟩
  rw [stored,@Encodable.encodek (VectorCode n) Primcodable.toEncodable v]
  rfl

def column (v : VectorCode n) :=
  vec (Net.unpack v.1).1 (Net.unpack v.1).2 v.2

theorem column_pr (n : ℕ) : Primrec (column (n := n)) :=
  vec_pr (Primrec.fst.comp (Net.unpack_pr.comp .fst))
    (Primrec.snd.comp (Net.unpack_pr.comp .fst)) .snd

theorem column_eq (v : VectorCode n) (i : Fin (n+2)) :
    (sep n).symm (read v) i = val (column v i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  change vec ((read v).1 0) ((read v).1 1) (read v).2 k.succ.succ = _
  simp [column,vec,read]

def use (n : ℕ) (l : List ℕ) (k : ℕ) := stored n (l.getD k 0)

theorem use_pr (n : ℕ) {l : α → List ℕ} {k : α → ℕ} (hl : Primrec l) (hk : Primrec k) :
    Primrec (fun a => use n (l a) (k a)) :=
  (stored_pr n).comp ((Primrec.list_getD 0).comp hl hk)

private theorem exact_prod {m : ℕ} {f : α → Fin m → ℂ}
    (h : ∀ i, Exact (fun a => f a i)) (s : Finset (Fin m)) :
    Exact (fun a => ∏ i ∈ s, f a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Exact.one (α := α))
  | @insert i s hi ih => simpa only [prod_insert hi] using (h i).mul ih

abbrev Args := ℕ × ℕ × List ℕ

def total (n : ℕ) (q : Args) :=
  ∑ k ∈ range q.2.1, monomial (point n q.1) (enumerate n k) • read (use n q.2.2 k)

private theorem exact_monomial (n : ℕ) : Exact (fun z : Args × ℕ =>
    (monomial (point n z.1.1) (enumerate n z.2) : ℂ)) := by
  simp only [mono_vec,point,LinearIsometryEquiv.symm_apply_apply,Complex.ofReal_prod,
    Complex.ofReal_pow]
  apply exact_prod
  intro i
  have hh : Exact (fun z : Args × ℕ => (Cube.pt (n+2) z.1.1 i : ℂ)) :=
    ⟨_,Primrec.fin_app.comp ((Cube.unpack_pr _).comp (Primrec.fst.comp .fst))
      (.const i),fun _ => rfl⟩
  exact hh.pow (Primrec.fin_app.comp ((multiVec_pr _).comp ((enumerate_pr _).comp .snd))
    (.const i))

private theorem exact_coord (i : Fin (n+2)) :
    Exact (fun q : Args => ((sep n).symm (total n q) i : ℂ)) := by
  simp only [total,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,
    Complex.ofReal_mul,column_eq]
  apply Exact.sum (Primrec.fst.comp .snd)
  refine (exact_monomial n).mul ?_
  have hv := use_pr n (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst (α := Args) (β := ℕ)))) .snd
  exact ⟨_,Primrec.fin_app.comp ((column_pr _).comp hv) (.const i),fun _ => rfl⟩

theorem prefix_eval (n : ℕ) :
    ∃ V : Args → ℕ, Primrec V ∧ ∀ q, point n (V q) = total n q := by
  choose v hv he using fun i : Fin (n+2) => exact_coord (n := n) i
  have hh : Primrec (fun q i => v i q) := tuple_pr hv
  refine ⟨_,(Cube.encode_pr _).comp hh,fun q => ?_⟩
  apply (sep n).symm.injective
  funext i
  simp only [point,LinearIsometryEquiv.symm_apply_apply,Cube.pt,Cube.unpack_encode]
  exact Complex.ofReal_injective (he i q)

end Plane.Pad.Power
