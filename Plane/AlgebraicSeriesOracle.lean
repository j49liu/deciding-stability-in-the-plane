import Plane.AlgebraicSeriesTerms
import Plane.SeriesOracleExact
import Plane.IsolateKnown

/-!
# Compiling exact algebraic Taylor data to an Euler oracle

Each coefficient query selects a rational point by strict comparisons.
A total-degree tail bound is converted to a cutoff in the paired ordering.
-/
noncomputable section
namespace Plane.AlgebraicSeries
open Euler Euler.Net Focal.Exact Scalar.Numeric

def vector (a : Isolates.Coeff) : Pt :=
  ![algebraicNames.val a.1,algebraicNames.val a.2]

structure Program where
  coeff : Isolates.Graph
  cutoff : ℕ → ℕ → ℕ → ℕ → Prop
  coeff_re : Isolates.Enumerable coeff
  cutoff_re : REPred (fun z : ℕ × ℕ × ℕ × ℕ => cutoff z.1 z.2.1 z.2.2.1 z.2.2.2)

structure Coefficients (g : Isolates.Graph) (e : ℕ) (A : Index → Pt) : Prop where
  get : ∀ i j, ∃ a, g e i j a
  exactCoeff : ∀ i j a, g e i j a → vector a = A (i,j)

structure Named (P : Program) (e : ℕ) (A : Index → Pt) (F : Pt → Pt) : Prop
    extends Coefficients P.coeff e A where
  zero : F 0 = 0
  represents : ∀ x, HasSum (term A x) (F x)
  stop : ∀ R d, 0 < d → ∃ N, P.cutoff e R d N
  tail : ∀ R d, 0 < d → ∀ N, P.cutoff e R d N → Series.AbsoluteTail A R d N

def Name (P : Program) (e : ℕ) (F : Pt → Pt) := ∃ A, Named P e A F

def Close (c : ℕ) (q : QCode) (d : ℕ) :=
  |(((q.1:ℝ) - q.2.1) - algebraicNames.val c * (q.2.2+1)) * d| < q.2.2 + 1

private theorem close_iff (c : ℕ) (q : QCode) {d : ℕ} (hd : 0 < d) :
    Close c q d ↔ |val q - algebraicNames.val c| < (1:ℝ)/d := by
  have h : 0 < (q.2.2:ℝ)+1 := by positivity
  rw [Close,Scalar.Numeric.val,div_sub' h.ne',abs_mul,abs_div,abs_of_pos h,abs_of_pos (by positivity : 0 < (d:ℝ)),
    div_lt_div_iff₀ h (by positivity),one_mul,mul_comm (algebraicNames.val c)]

variable {α : Type} [Primcodable α] {c d : α → ℕ} {q : α → QCode}
    {a : α → Isolates.Coeff} {i : α → ℕ}

private theorem close_re (hc : Primrec c) (hq : Primrec q) (hd : Primrec d) :
    REPred (fun x => Close (c x) (q x) (d x)) := by
  have hu := Known.nat algebraicNames (Primrec.fst.comp hq)
  have hv := Known.nat algebraicNames (Primrec.fst.comp (Primrec.snd.comp hq))
  have hw := (Known.nat algebraicNames (Primrec.snd.comp (Primrec.snd.comp hq))).add (Known.one _)
  have hz := ((hu.sub hv).sub ((Known.code _ hc).mul hw)).mul (Known.nat _ hd)
  apply (both (hw.neg.lt_re hz) (hz.lt_re hw)).of_eq
  intro x
  exact abs_lt.symm

def Near (a : Isolates.Coeff) (i d : ℕ) :=
  Close a.1 (unpack i).1 d ∧ Close a.2 (unpack i).2 d

theorem near_iff (a : Isolates.Coeff) (i : ℕ) {d : ℕ} (hd : 0 < d) :
    Near a i d ↔ ‖pt i - vector a‖ < (1:ℝ)/d := by
  rw [Near,close_iff _ _ hd,close_iff _ _ hd,norm_point,max_lt_iff]
  rfl

theorem near_re (ha : Primrec a) (hi : Primrec i) (hd : Primrec d) :
    REPred (fun x => Near (a x) (i x) (d x)) :=
  both (close_re (Primrec.fst.comp ha) (Primrec.fst.comp (unpack_pr.comp hi)) hd)
    (close_re (Primrec.snd.comp ha) (Primrec.snd.comp (unpack_pr.comp hi)) hd)

variable (P : Program)

private def forCutoff : Series.Taylor where
  coeff := P.cutoff
  cutoff := P.cutoff
  coeff_re := P.cutoff_re
  cutoff_re := P.cutoff_re


def compile : Series.Program where
  coeff e k d i := ∃ a, P.coeff e k.unpair.1 k.unpair.2 a ∧ Near a i d
  cutoff := (Series.compile (forCutoff P)).cutoff
  coeff_re := by
    apply enum_exists
    have hk : Primrec (fun z : (ℕ × ℕ × ℕ × ℕ) × Isolates.Coeff => z.1.2.1.unpair) :=
      Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp .fst))
    have hc := P.coeff_re
    unfold Isolates.Enumerable at hc
    have hq := Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := Isolates.Coeff)))
    have hm := pre hc ((Primrec.fst.comp .fst).pair ((Primrec.fst.comp hk).pair
      ((Primrec.snd.comp hk).pair .snd)))
    have ht := near_re (Primrec.snd (α := ℕ × ℕ × ℕ × ℕ) (β := Isolates.Coeff))
      (Primrec.snd.comp hq) (Primrec.fst.comp hq)
    exact both hm ht
  cutoff_re := (Series.compile (forCutoff P)).cutoff_re

variable {P} {e : ℕ} {A : Index → Pt} {F : Pt → Pt}

theorem Named.compile (h : Named P e A F) :
    Series.Names (compile P) e (A ∘ Nat.unpair) F := by
  constructor
  · intro z
    have hs := Nat.pairEquiv.symm.hasSum_iff.mpr (h.represents z)
    exact hs
  · intro k d hd
    obtain ⟨a,ha⟩ := h.get k.unpair.1 k.unpair.2
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp dense (vector a) (1/(d:ℝ)) (by positivity)
    rw [dist_comm,dist_eq_norm] at hi
    exact ⟨i,a,ha,(near_iff a i hd).mpr hi⟩
  · rintro k d hd i ⟨a,ha,hi⟩
    rw [Function.comp_apply,← h.exactCoeff _ _ _ ha]
    exact ((near_iff a i hd).mp hi).le
  · intro R d hd
    obtain ⟨N,hN⟩ := h.stop R d hd
    exact ⟨_,N,hN,rfl⟩
  · rintro R d hd _ ⟨N,hN,rfl⟩
    exact (h.tail R d hd N hN).paired hd

end Plane.AlgebraicSeries
