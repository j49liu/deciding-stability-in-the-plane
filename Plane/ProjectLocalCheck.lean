import Plane.ProjectLocalRE

/-! # Enumerating the certificates for the two local alternatives -/
noncomputable section
namespace Plane.Isolates.Level.Project
open Euler
open Focal.Exact (Known algebraicNames)
open BlowupJet.Axis (Labels)

private theorem edge_iff (p : Code) (u : ℝ) :
    (∀ t, run p t u = 0) ↔ ∀ i < weight p + 1, run p i u = 0 :=
  ⟨fun h i _ => h i,(Degree.code p u).2.equal (Shape.const 0 _)⟩

theorem edge_re : REPred Edge := by
  unfold Edge
  simp only [edge_iff]
  have h := Known.nat algebraicNames (Primrec.snd (α := Code) (β := ℕ))
  exact either
    (enum_all (Primrec.succ.comp weight_pr) ((run_known .fst h (Known.zero _)).eq_re
      (Known.zero _)))
    (enum_all (Primrec.succ.comp weight_pr) ((run_known .fst h (Known.one _)).eq_re
      (Known.zero _)))

section
variable {α : Type} [Primcodable α] {p q d E A B r : α → Code}
  {n i : α → ℕ} {L : α → Labels}

theorem small_re (hl : Primrec L) (hi : Primrec i) : REPred (fun x => Small (L x) (i x)) := by
  apply both ((Known.zero _).lt_re (Known.code algebraicNames hi))
  have ht := Primrec.fst (α := α) (β := ℕ)
  have hv := Known.code algebraicNames
    (Primrec.fst.comp ((Primrec.list_getD (0,0)).comp (hl.comp ht) .snd))
  have hu := Known.code algebraicNames (hi.comp ht)
  apply (enum_all (P := fun a j =>
      read ((L a).getD j (0,0)).1 ≤ 0 ∨ read (i a) < read ((L a).getD j (0,0)).1)
    (Primrec.list_length.comp hl)
    (either (BlowupJet.Eigen.le_re hv (Known.zero _)) (hu.lt_re hv))).of_eq
  intro a
  constructor
  · intro h v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    simpa only [List.getD_eq_getElem _ _ hj] using h j hj
  · intro h j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact h _ (List.getElem_mem hj)

private theorem choice_re (b : Bool) (hq : Primrec q) (hi : Primrec i) :
    REPred (fun a =>
      if b then ∀ u ∈ unit, run (q a) (read (i a)) u ≠ 0
      else ∃ j, read j ∈ unit ∧ run (q a) (read (i a)) (read j) = 0) := by
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    apply enum_exists
    have hy := Known.code algebraicNames (Primrec.snd (α := α) (β := ℕ))
    have hx := Known.code algebraicNames (hi.comp (Primrec.fst (α := α) (β := ℕ)))
    exact both (both (BlowupJet.Eigen.le_re (Known.zero _) hy)
        (BlowupJet.Eigen.le_re hy (Known.one _)))
      ((run_known (hq.comp .fst) hx hy).eq_re (Known.zero _))
  · exact fiber_re hq hi

private theorem local_re (b : Bool) (hp : Primrec p) (hq : Primrec q)
    (hd : Primrec d) (he : Primrec E) (hn : Primrec n) (ha : Primrec A)
    (hb : Primrec B) (hr : Primrec r) (hl : Primrec L) (hi : Primrec i) :
    REPred (fun a => Power (p a) (q a) (d a) (n a) ∧ Power (q a) (p a) (E a) 1 ∧
      CheckRegular (q a) (A a) (B a) (r a) 0 ∧
      Roots (weight (r a)) (fun t => run (r a) t 0) (L a) ∧ Small (L a) (i a) ∧
      (if b then ∀ u ∈ unit, run (q a) (read (i a)) u ≠ 0
       else ∃ j, read j ∈ unit ∧ run (q a) (read (i a)) (read j) = 0)) := by
  have hroots := roots_re (f := fun a t => run (r a) t 0) (weight_pr.comp hr)
    (run_known (hr.comp .fst) (Known.nat _ .snd) (Known.zero _)) hl
  exact both (power_re hp hq hd hn) (both (power_re hq hp he (.const 1))
    (both (check_regular_re hq ha hb hr (.const 0))
      (both hroots (both (small_re hl hi) (choice_re b hq hi)))))

end

private abbrev LocalData := Code × Code × Code × ℕ × Code × Code × Code × Labels × ℕ

theorem localCheck_re (b : Bool) : REPred (fun p => LocalCheck p b) := by
  let P (p : Code) (a : LocalData) :=
    Power p a.1 a.2.1 a.2.2.2.1 ∧ Power a.1 p a.2.2.1 1 ∧
    CheckRegular a.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 0 ∧
    Roots (weight a.2.2.2.2.2.2.1) (fun t => run a.2.2.2.2.2.2.1 t 0) a.2.2.2.2.2.2.2.1 ∧
    Small a.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2 ∧
    (if b then ∀ u ∈ unit, run a.1 (read a.2.2.2.2.2.2.2.2) u ≠ 0
     else ∃ j, read j ∈ unit ∧ run a.1 (read a.2.2.2.2.2.2.2.2) (read j) = 0)
  apply (enum_exists (P := P) ?_).of_eq
  · intro p
    simp only [LocalCheck,Prod.exists,P]
  have h₀ := Primrec.snd (α := Code) (β := LocalData)
  have h₁ := Primrec.snd.comp h₀
  have h₂ := Primrec.snd.comp h₁
  have h₃ := Primrec.snd.comp h₂
  have h₄ := Primrec.snd.comp h₃
  have h₅ := Primrec.snd.comp h₄
  have h₆ := Primrec.snd.comp h₅
  have h₇ := Primrec.snd.comp h₆
  exact local_re b .fst (Primrec.fst.comp h₀) (Primrec.fst.comp h₁)
    (Primrec.fst.comp h₂) (Primrec.fst.comp h₃) (Primrec.fst.comp h₄)
    (Primrec.fst.comp h₅) (Primrec.fst.comp h₆) (Primrec.fst.comp h₇)
    (Primrec.snd.comp h₇)

end Plane.Isolates.Level.Project
