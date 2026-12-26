import Plane.IsolateSector

/-! # Effective evaluation of the finite certificate data -/
noncomputable section

namespace Plane.Focal.Exact.Known
variable {D : Exact} {α β : Type} [Primcodable α] [Primcodable β] {f g : α → ℝ}

theorem comp (hf : D.Known f) {u : β → α} (hu : Primrec u) :
    D.Known (fun i => f (u i)) := by
  obtain ⟨v,hv,he⟩ := hf
  exact ⟨_,hv.comp hu.to_comp,fun _ => he _⟩

theorem neg (hf : D.Known f) : D.Known (fun i => -f i) := by
  obtain ⟨n,hn⟩ := D.rat (-1)
  have hv : D.Known (fun _ : α => -1) := ⟨_,.const n,fun _ => by simpa using hn⟩
  simpa using hv.mul hf

theorem sub (hf : D.Known f) (hg : D.Known g) : D.Known (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem lt_comp (v : ℕ → ℝ) (hv : REPred (fun p : ℕ × ℕ => v p.1 < v p.2))
    {u w : α → ℕ} (hu : Computable u) (hw : Computable w) :
    REPred (fun i => v (u i) < v (w i)) :=
  Partrec.comp hv (hu.pair hw)

theorem lt_re (hf : algebraicNames.Known f) (hg : algebraicNames.Known g) :
    REPred (fun i => f i < g i) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  apply (show REPred (fun i => algebraicNames.val (u i) < algebraicNames.val (v i)) from
    lt_comp algebraicNames.val algebraic_comparisons.1.to_re hu hv).of_eq
  intro i
  rw [he,hv']

end Plane.Focal.Exact.Known

namespace Plane.Isolates.Level
open Focal.Exact

variable {α : Type} [Primcodable α] {p : α → Code} {t u : α → ℝ}
    {n T : α → ℕ}

abbrev Value (f : α → ℝ) := algebraicNames.Known f

theorem weight_pr : Primrec weight := by
  apply (Primrec.list_foldr (h := fun _ z => (z.1.1+z.1.2.1)+z.2)
    (Primrec.id (α := Code)) (.const (0:ℕ))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp .snd))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp .snd))))
      (Primrec.snd.comp .snd))).of_eq
  intro p
  simp only [id_eq]
  induction p with
  | nil => rfl
  | cons v p ih => simp [ih]

theorem bound_known (hp : Primrec p) : Value (fun i => bound (p i)) := by
  refine Known.list (0,0,0) hp (f := fun _ v =>
    (1+read v.2.2 ^ 2) * ((v.1+v.2.1:ℕ):ℝ)) ?_
  exact ((Known.one _).add
    ((Known.code _ (Primrec.snd.comp (Primrec.snd.comp .snd))).pow (.const 2))).mul
      (Known.nat _ (Primrec.nat_add.comp (Primrec.fst.comp .snd)
        (Primrec.fst.comp (Primrec.snd.comp .snd))))

theorem run_known (hp : Primrec p) (ht : Value t) (hu : Value u) :
    Value (fun i => run (p i) (t i) (u i)) := by
  have hl := Known.list (D := algebraicNames) ((0,0,0):Term) hp (f := fun i v =>
    read v.2.2 * t i ^ v.1 * u i ^ v.2.1)
    (((Known.code _ (Primrec.snd.comp (Primrec.snd.comp .snd))).mul
      ((ht.comp .fst).pow (Primrec.fst.comp .snd))).mul
      ((hu.comp .fst).pow (Primrec.fst.comp (Primrec.snd.comp .snd))))
  convert hl using 1
  funext i
  induction p i with
  | nil => simp
  | cons v p ih => simp [ih]

theorem slope_known (hp : Primrec p) (ht : Value t) (hu : Value u) :
    Value (fun i => slope (p i) (t i) (u i)) := by
  have hj : Primrec (fun i : α × Term => i.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  have hl := Known.list (D := algebraicNames) ((0,0,0):Term) hp (f := fun i v =>
    read v.2.2 * t i ^ v.1 * (v.2.1:ℝ) * u i ^ (v.2.1-1))
    ((((Known.code _ (Primrec.snd.comp (Primrec.snd.comp .snd))).mul
      ((ht.comp .fst).pow (Primrec.fst.comp .snd))).mul (Known.nat _ hj)).mul
      ((hu.comp .fst).pow (Primrec.nat_sub.comp hj (.const 1))))
  convert hl using 1
  funext i
  induction p i with
  | nil => simp
  | cons v p ih => simp [ih]

theorem axis_known (s : Side) (i : Fin 2) (ht : Value t) (hu : Value u) :
    Value (fun x => axis s (t x) (u x) i) := by
  have ha : Value (fun x => dir s.2 (t x)) := by
    unfold dir
    split <;> first | exact ht | exact ht.neg
  have hb : Value (fun x => other (t x) (u x)) :=
    ht.mul ((hu.add hu).sub (Known.one _))
  unfold axis
  split <;> fin_cases i <;> first | exact ha | exact hb

theorem component_known (s : Side) (i : Fin 2) (hn : Primrec n) (hT : Primrec T)
    (ht : Value t) (hu : Value u) :
    Value (fun x => component read s (n x) (T x) i (t x) (u x)) := by
  unfold component
  apply Known.sum (Primrec.succ.comp hn)
  apply Known.sum (Primrec.succ.comp .snd)
  have hx : Primrec (fun p : (α × ℕ) × ℕ => p.1.1) := Primrec.fst.comp .fst
  have hk : Primrec (fun p : (α × ℕ) × ℕ => p.1.2) := Primrec.snd.comp .fst
  have hv := at_pr.comp ((hT.comp hx).pair (hk.pair .snd))
  have he : Primrec (fun p : (α × ℕ) × ℕ => entry (atIndex (T p.1.1) p.1.2 p.2) i) := by
    unfold entry
    split <;> first | exact Primrec.fst.comp hv | exact Primrec.snd.comp hv
  exact ((((axis_known s 0 ht hu).comp hx).pow .snd).mul
    (((axis_known s 1 ht hu).comp hx).pow (Primrec.nat_sub.comp hk .snd))).mul
      (Known.code _ he)

theorem squares_known (s : Side) (hn : Primrec n) (hT : Primrec T)
    (ht : Value t) (hu : Value u) :
    Value (fun x => squares s (n x) (T x) (t x) (u x)) :=
  ((component_known s 0 hn hT ht hu).pow (.const 2)).add
    ((component_known s 1 hn hT ht hu).pow (.const 2))

end Plane.Isolates.Level
