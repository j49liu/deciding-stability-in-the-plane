import Plane.FocalExact

/-! # Lists of monomials as finite witnesses -/
noncomputable section
namespace Plane.Focal.Exact
open Finset
abbrev Row := List (ℕ × ℕ)
abbrev Witness := List Row
abbrev Jet := Row × Row

variable (D : Exact)

def term (d : ℕ) (t : ℕ × ℕ) : Scalar Unit :=
  scale (fun _ => D.val t.2) (mon (d-t.1) (min t.1 d))

def row (d : ℕ) (w : Row) : Scalar Unit := (w.map (D.term d)).sum

theorem term_form (d : ℕ) (t : ℕ × ℕ) : Form D.algebra d (D.term d t) := by
  have hh := Form.term (D.named t.2) (d-t.1) (min t.1 d)
  rwa [show d-t.1 + min t.1 d = d by omega] at hh

theorem row_form (d : ℕ) (w : Row) : Form D.algebra d (D.row d w) := by
  induction w with
  | nil => simpa [row] using Form.zero (A := D.algebra) d
  | cons t w ih => simpa [row] using (D.term_form d t).add ih

theorem represents {d : ℕ} {H : Scalar Unit} (h : Form D.algebra d H) :
    ∃ w, D.row d w = H := by
  induction h with
  | zero => exact ⟨[],by simp [row]⟩
  | @term c hc i j =>
    obtain ⟨k,hk⟩ := hc
    refine ⟨[(j,k)],?_⟩
    funext a z
    simp [row,term,scale,hk]
  | add _ _ ih ik =>
    obtain ⟨u,rfl⟩ := ih
    obtain ⟨v,rfl⟩ := ik
    exact ⟨u++v,by simp [row]⟩

def oneCode := (D.rat 1).choose
def base : Row := [(0,D.oneCode),(2,D.oneCode)]
def entries (w : Witness) (i : ℕ) := if i = 0 then D.base else w.getD i []
def candidate (w : Witness) (i : ℕ) := D.row (i+2) (D.entries w i)

theorem start (w : Witness) : D.candidate w 0 = rad := by
  funext a z
  have h : D.val D.oneCode = 1 := (D.rat 1).choose_spec.trans Rat.cast_one
  simp [candidate,entries,base,row,term,scale,mon,rad,h]

theorem table_get {X : Type} (g : ℕ → X) (d : X) {N i : ℕ} (hi : i < N) :
    (List.ofFn (fun j : Fin N => g j)).getD i d = g i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa only [List.length_ofFn]),
    List.getElem_ofFn]
  rfl

theorem represents_prefix {V : ℕ → Scalar Unit} (h : ∀ i, Form D.algebra (i+2) (V i))
    (h0 : V 0 = rad) (N : ℕ) : ∃ w, ∀ i ≤ N, D.candidate w i = V i := by
  choose g hg using fun i => D.represents (h i)
  refine ⟨List.ofFn (fun i : Fin (N+1) => g i),fun i hi => ?_⟩
  by_cases h : i = 0
  · rw [h,D.start,h0]
  · rw [candidate,entries,ite_eq_right h,table_get g [] (show i < N+1 by omega),hg]

def value (d : ℕ) (w : Row) (k : ℕ) :=
  (w.map (fun t => D.val t.2 * (k:ℝ)^(min t.1 d))).sum

def slope (d : ℕ) (w : Row) (k : ℕ) (x y : ℝ) :=
  (w.map (fun t => D.val t.2 * (((d-t.1:ℕ):ℝ) * (k:ℝ)^(min t.1 d) * x +
    ((min t.1 d:ℕ):ℝ) * (k:ℝ)^(min t.1 d - 1) * y))).sum

theorem value_eq (d : ℕ) (w : Row) (k : ℕ) :
    D.value d w k = D.row d w () (line k) := by
  induction w with
  | nil => simp [row,value]
  | cons t w ih =>
    rw [show D.row d (t::w) = D.term d t + D.row d w by simp [row]]
    simp only [value,List.map_cons,List.sum_cons] at ih ⊢
    simp [ih,term,scale,mon,line]

theorem slope_eq (d : ℕ) (w : Row) (k : ℕ) (F : Vector Unit) :
    D.slope d w k (F () (line k)).re (F () (line k)).im = Lie (D.row d w) F () (line k) := by
  induction w with
  | nil => simp [slope,row,lie_zero]
  | cons t w ih =>
    rw [show D.row d (t::w) = D.term d t + D.row d w by simp [row],
      (D.term_form d t).lie_add (D.row_form d w)]
    simp only [slope,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Pi.add_apply,Pi.add_apply,term,(Form.mono D.algebra _ _).lie_smul]
    simp [scale,mon_lie,line]

variable {β : Type} [Primcodable β] {d k : β → ℕ} {w : β → Row}
    {x y : β → ℝ}

theorem value_known (hd : Primrec d) (hw : Primrec w) (hk : Primrec k) :
    D.Known (fun i => D.value (d i) (w i) (k i)) := by
  refine Known.list (0,0) (f := fun i t =>
    D.val t.2 * (k i:ℝ)^(min t.1 (d i))) hw ?_
  exact (Known.code D (Primrec.snd.comp .snd)).mul
    ((Known.nat D (hk.comp .fst)).pow
      (Primrec.nat_min.comp (Primrec.fst.comp .snd) (hd.comp .fst)))

theorem slope_known (hd : Primrec d) (hw : Primrec w) (hk : Primrec k)
    (hx : D.Known x) (hy : D.Known y) :
    D.Known (fun i => D.slope (d i) (w i) (k i) (x i) (y i)) := by
  refine Known.list (0,0) (f := fun i t => D.val t.2 *
    ((((d i-t.1):ℕ):ℝ) * (k i:ℝ)^(min t.1 (d i)) * x i +
      ((min t.1 (d i):ℕ):ℝ) * (k i:ℝ)^(min t.1 (d i) - 1) * y i)) hw ?_
  have ht : Primrec (fun p : β × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp .snd
  have hj := Primrec.nat_min.comp ht (hd.comp .fst)
  have hu := Known.nat D (hk.comp (Primrec.fst (β := ℕ × ℕ)))
  obtain ⟨u,hu',hu''⟩ := hx
  obtain ⟨v,hv',hv''⟩ := hy
  exact (Known.code D (Primrec.snd.comp .snd)).mul
    ((((Known.nat D (Primrec.nat_sub.comp (hd.comp .fst) ht)).mul (hu.pow hj)).mul
      ⟨_,hu'.comp .fst,fun _ => hu'' _⟩).add
    (((Known.nat D hj).mul (hu.pow (Primrec.nat_sub.comp hj (.const 1)))).mul
      ⟨_,hv'.comp .fst,fun _ => hv'' _⟩))

end Plane.Focal.Exact
