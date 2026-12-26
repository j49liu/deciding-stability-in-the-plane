import Plane.PoleProjectEnum

/-!
# Enumerating the projection certificates

A bounded integer grid checks the polynomial identity. The remaining
checks concern a root list, a finite set of sample points and the
univariate polynomials on the corresponding fibers.
-/
noncomputable section
namespace Plane.Isolates.Level.Project
open Euler
open Focal.Exact (Known algebraicNames)
open BlowupJet.Axis (Labels)

theorem power_iff (p q d : Code) (n : ℕ) :
    Power p q d n ↔
    ∀ i < weight q * n + (weight p + weight d) + 1,
      ∀ j < weight q * n + (weight p + weight d) + 1,
        run q i j ^ n = run p i j * run d i j := by
  refine ⟨fun h i _ j _ => h i j,?_⟩
  exact (((Degree.code q).pow n).weaken (Nat.le_add_right _ _)).equal
    (((Degree.code p).mul (Degree.code d)).weaken (Nat.le_add_left _ _))

section
variable {α : Type} [Primcodable α] {p q d A B r : α → Code} {n : α → ℕ}
    {L : α → Labels} {w : α → List ℕ}

theorem power_re (hp : Primrec p) (hq : Primrec q) (hd : Primrec d) (hn : Primrec n) :
    REPred (fun a => Power (p a) (q a) (d a) (n a)) := by
  simp only [power_iff]
  have hk := Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (weight_pr.comp hq) hn)
    (Primrec.nat_add.comp (weight_pr.comp hp) (weight_pr.comp hd)))
  apply enum_all hk
  apply enum_all (hk.comp .fst)
  have ht := Primrec.fst (α := α × ℕ) (β := ℕ)
  have hx := Primrec.fst.comp ht
  have hi := Known.nat algebraicNames (Primrec.snd.comp ht)
  have hj := Known.nat algebraicNames (Primrec.snd (α := α × ℕ) (β := ℕ))
  exact ((run_known (hq.comp hx) hi hj).pow (hn.comp hx)).eq_re
    ((run_known (hp.comp hx) hi hj).mul (run_known (hd.comp hx) hi hj))

theorem samples_re (hq : Primrec q) (hw : Primrec w) :
    REPred (fun a => ∀ i ∈ w a, read i = 0 ∨ ∀ u ∈ unit, run (q a) (read i) u ≠ 0) := by
  apply Foliate.Grid.all_re (P := fun a i =>
    read i = 0 ∨ ∀ u ∈ unit, run (q a) (read i) u ≠ 0) hw
  exact either ((Known.code algebraicNames .snd).eq_re (Known.zero _))
    (fiber_re (hq.comp .fst) .snd)

private theorem checks_re (hp : Primrec p) (hq : Primrec q) (hd : Primrec d)
    (hn : Primrec n) (ha : Primrec A) (hb : Primrec B) (hr : Primrec r)
    (hl : Primrec L) (hw : Primrec w) :
    REPred (fun a => Power (p a) (q a) (d a) (n a) ∧ CheckRegular (q a) (A a) (B a) (r a) 0 ∧
      Roots (weight (r a)) (fun t => run (r a) t 0) (L a) ∧ Foliate.Grid.Full (L a) (w a) ∧
      ∀ i ∈ w a, read i = 0 ∨ ∀ u ∈ unit, run (q a) (read i) u ≠ 0) := by
  have hroots := roots_re (f := fun a t => run (r a) t 0) (weight_pr.comp hr)
    (run_known (hr.comp .fst) (Known.nat _ .snd) (Known.zero _)) hl
  have hg := Euler.pre Foliate.Grid.full_re (hl.pair hw)
  exact both (power_re hp hq hd hn) (both (check_regular_re hq ha hb hr (.const 0))
    (both hroots (both hg (samples_re hq hw))))

end

private abbrev Data := Code × Code × ℕ × Code × Code × Code × Labels × List ℕ

theorem certificate_re : REPred Certificate := by
  let P (p : Code) (a : Data) :=
    Power p a.1 a.2.1 a.2.2.1 ∧
    CheckRegular a.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 0 ∧
    Roots (weight a.2.2.2.2.2.1) (fun t => run a.2.2.2.2.2.1 t 0) a.2.2.2.2.2.2.1 ∧
    Foliate.Grid.Full a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2 ∧
    ∀ i ∈ a.2.2.2.2.2.2.2, read i = 0 ∨ ∀ u ∈ unit, run a.1 (read i) u ≠ 0
  apply (enum_exists (P := P) ?_).of_eq
  · intro p
    simp only [Certificate,Prod.exists,P]
  have h₀ := Primrec.snd (α := Code) (β := Data)
  have h₁ := Primrec.snd.comp h₀
  have h₂ := Primrec.snd.comp h₁
  have h₃ := Primrec.snd.comp h₂
  have h₄ := Primrec.snd.comp h₃
  have h₅ := Primrec.snd.comp h₄
  have h₆ := Primrec.snd.comp h₅
  exact checks_re .fst (Primrec.fst.comp h₀) (Primrec.fst.comp h₁)
    (Primrec.fst.comp h₂) (Primrec.fst.comp h₃) (Primrec.fst.comp h₄)
    (Primrec.fst.comp h₅) (Primrec.fst.comp h₆) (Primrec.snd.comp h₆)

end Plane.Isolates.Level.Project
