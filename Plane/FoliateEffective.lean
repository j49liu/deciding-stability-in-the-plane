import Plane.FoliateProgram
import Plane.FoliateScanRE
import Plane.FoliateCheck
import Plane.ResolveSearch

/-! # Effective real reduction from algebraic Taylor data -/
noncomputable section
namespace Plane.Foliate
open Euler Euler.Net AlgebraicSeries BlowupJet
open Eigen (Input)

set_option maxHeartbeats 750000 in
theorem children_re {Y : ℕ → Input → Prop}
    (hy : REPred (fun p : ℕ × Input => Y p.1 p.2)) :
    REPred (fun p : ℕ × Input => children (Y p.1) p.2) := by
  unfold children
  apply scan_re (Decision.index.comp .snd)
  intro s
  have ha := Primrec.fst.comp (Primrec.fst (α := ℕ × Input) (β := ℕ))
  have hb := Primrec.snd.comp (Primrec.fst (α := ℕ × Input) (β := ℕ))
  exact Euler.pre (P := fun p : ℕ × Eigen.ChildInput => Eigen.check s (Y p.1) p.2)
    (check_re s hy) (ha.pair ((request_pr s).comp (hb.pair .snd)))

theorem root_re {Y : ℕ → Input → Prop}
    (hy : REPred (fun p : ℕ × Input => Y p.1 p.2)) :
    REPred (fun p : ℕ × ℕ => atRoot (Y p.1) p.2) := by
  unfold atRoot
  apply scan_re .snd
  intro s
  have ha := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
  have hb := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
  exact Euler.pre (P := fun p : ℕ × Eigen.ChildInput => Eigen.check s (Y p.1) p.2)
    (check_re s hy) (ha.pair ((Primrec.const false).pair
    ((Primrec.const false).pair (hb.pair .snd))))

theorem program {Z : Input → Prop} (h : REPred Z) :
    Scalar.Enumerable (fun n e => atRoot ((extend Z)^[n] Z) e) := by
  apply root_re (Y := fun n => (extend Z)^[n] Z)
  exact iterate_re h (T := extend Z) (fun hy =>
    either (Euler.pre h .snd) (children_re hy))

set_option maxHeartbeats 600000 in
/-- A single uniform positive test checks a proposed bound on the
number of additional blow-ups after the first one. Every isolated
real singularity has some accepted bound. -/
theorem effective {g : Isolates.Graph} (hg : Isolates.Enumerable g) :
    ∃ R : ℕ → ℕ → Prop, Scalar.Enumerable R ∧
      ∀ {e A F}, Coefficients g e A → Resolve.Expansion A F → Alone F →
        (∀ n, R e n ↔ ∃ (m : Bool → ℝ → ℕ) (G : Bool → ℝ → Pt → Pt),
          (∀ s c, Step A F s c (m s c) (G s c)) ∧
          ∀ s c, (s = true → c = 0) → Level n (child A s c (m s c)) (G s c) false) ∧
        ∃ n, R e n := by
  obtain ⟨Z,_,hz,_,ht⟩ := terminal_decision machine_re
  have hZ : Correct Z Terminal := fun he b x y hx hy => (ht he b x y hx hy).1
  let R := fun n e => atRoot ((extend Z)^[n] Z) e
  have hu : Scalar.Enumerable R := program hz
  refine ⟨fun e n => R n (BlowupJet.compile hg e),
    Resolve.use_re .snd ((compile_pr hg).comp .fst) hu,?_⟩
  intro e A F he hf ha
  have hh (n : ℕ) := root_correct (iterate_correct hZ n) ((recode hg).mpr he)
  obtain ⟨n,hn⟩ := root_depth hf ha
  exact ⟨fun k => (hh k).trans (root_iff hf ha),n,(hh n).mpr hn⟩

end Plane.Foliate
