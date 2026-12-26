import Plane.PoleProjectRoots

/-!
# Certifying that a vertical fiber misses the zero set

For a nonzero polynomial with algebraic coefficients, every real root is
algebraic. A root list certifies nonvanishing on the closed unit interval
when each listed root has a nonzero imaginary part or a real part outside
the interval. The identically zero polynomial already vanishes at zero.
-/
noncomputable section
namespace Plane.Isolates.Level.Project
open Euler
open BlowupJet.Axis (Labels)
open Focal.Exact (algebraicNames Known algebraic_range)

theorem read_alg (i : ℕ) : IsAlgebraic ℚ (read i) := (algebraic_range _).mp ⟨i,rfl⟩

theorem run_alg (q : Code) {t u : ℝ} (ht : IsAlgebraic ℚ t) (hu : IsAlgebraic ℚ u) :
    IsAlgebraic ℚ (run q t u) := by
  induction q with
  | nil => rw [run_nil]; exact isAlgebraic_zero
  | cons v q ih =>
    rw [run_cons]
    exact (((read_alg v.2.2).mul (ht.pow _)).mul (hu.pow _)).add ih

private def clear (L : Labels) :=
  ∀ r ∈ L, read r.2 ≠ 0 ∨ read r.1 < 0 ∨ 1 < read r.1

private theorem clear_iff {m : ℕ} {f : ℝ → ℝ} {L : Labels}
    (hr : Roots m f L) (hs : Shape m f) :
    clear L ↔ ∀ u ∈ unit, f u ≠ 0 := by
  constructor
  · intro h u hu hz
    obtain ⟨r,hm,rfl,he⟩ := (hr.iff hs u).mp hz
    rcases h r hm with hn|hl|hh
    · exact hn he
    · exact hl.not_ge hu.1
    exact hh.not_ge hu.2
  intro h r hm
  by_contra! hn
  exact h _ ⟨hn.2.1,hn.2.2⟩ ((hr.iff hs _).mpr ⟨r,hm,rfl,hn.1⟩)

theorem fiber_alg (q : Code) (i : ℕ)
    (h : ∀ u ∈ unit, IsAlgebraic ℚ u → run q (read i) u ≠ 0) :
    ∀ u ∈ unit, run q (read i) u ≠ 0 := by
  have hs := (Degree.code q (read i)).1
  obtain ⟨L,hr⟩ := roots_exists hs
    (fun n => run_alg q (read_alg i) (isAlgebraic_natCast n))
    ⟨0,h 0 ⟨le_rfl,zero_le_one⟩ isAlgebraic_zero⟩
  intro u hu he
  obtain ⟨r,_,rfl,_⟩ := (hr.iff hs u).mp he
  exact h _ hu (read_alg _) he

private theorem fiber_iff (q : Code) (i : ℕ) :
    (∀ u ∈ unit, run q (read i) u ≠ 0) ↔
      ∃ L, Roots (weight q) (run q (read i)) L ∧ clear L := by
  have hs := (Degree.code q (read i)).1
  constructor
  · intro h
    obtain ⟨L,hr⟩ := roots_exists hs
      (fun n => run_alg q (read_alg i) (isAlgebraic_natCast n)) ⟨0,h 0 ⟨le_rfl,zero_le_one⟩⟩
    exact ⟨L,hr,(clear_iff hr hs).mpr h⟩
  rintro ⟨L,hr,hc⟩
  exact (clear_iff hr hs).mp hc

private theorem clear_re : REPred clear := by
  let p (L : Labels) (n : ℕ) := L.getD n (0,0)
  have hp : Primrec (fun a : Labels × ℕ => p a.1 a.2) := Primrec.list_getD (0,0)
  have hx := Known.code algebraicNames (Primrec.fst.comp hp)
  have hy := Known.code algebraicNames (Primrec.snd.comp hp)
  apply (enum_all (P := fun L n =>
      read (p L n).2 ≠ 0 ∨ read (p L n).1 < 0 ∨ 1 < read (p L n).1)
    Primrec.list_length (either (hy.ne_re (Known.zero _)) (either (hx.lt_re (Known.zero _))
      ((Known.one _).lt_re hx)))).of_eq
  intro L
  constructor
  · intro h r hr
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hr
    simpa only [p,List.getD_eq_getElem _ _ hn] using h n hn
  intro h n hn
  exact h _ (by simp only [p,List.getD_eq_getElem _ _ hn]; exact List.getElem_mem hn)

theorem fiber_re {α : Type} [Primcodable α] {q : α → Code} {i : α → ℕ}
    (hq : Primrec q) (hi : Primrec i) :
    REPred (fun a => ∀ u ∈ unit, run (q a) (read (i a)) u ≠ 0) := by
  have ha := Primrec.fst (α := α) (β := Labels)
  have hr := roots_re (f := fun a : α × Labels => run (q a.1) (read (i a.1)))
    (weight_pr.comp (hq.comp ha))
    (run_known (hq.comp (ha.comp .fst)) (Known.code _ (hi.comp (ha.comp .fst)))
      (Known.nat _ .snd)) .snd
  apply (enum_exists (P := fun a L => Roots (weight (q a)) (run (q a) (read (i a))) L ∧ clear L)
    (both hr (Euler.pre clear_re .snd))).of_eq
  exact fun a => (fiber_iff _ _).symm

end Plane.Isolates.Level.Project
