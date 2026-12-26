import Plane.PoleRaysUniversal
import Plane.IsolateKnown

/-!
# Rational table entries as exact algebraic names

For q = (a-b)/(d+1), shift q by b+1. The shifted root belongs to the
open interval (1/2,a+b+2). A linear polynomial and these endpoints
give a primitive recursive algebraic name, including for zero.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart.Rational
open Scalar.Numeric Euler
open Focal.Exact (algebraicNames Known algebraic_range)

def rationalLabel (q : QCode) : Focal.Alg.Label :=
  ([(1,natQ 1),(0,negQ (addQ q (natQ (q.2.1+1))))],
    invQ (natQ 2),natQ (q.1+q.2.1+2),q.2.1+1)

theorem rationalLabel_pr : Primrec rationalLabel := by
  have hb := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ))
  have hs := Primrec.succ.comp hb
  have hc := negQ_pr.comp (addQ_pr.comp .id (natQ_pr.comp hs))
  have ht := Primrec.nat_add.comp (Primrec.nat_add.comp .fst hb) (.const 2)
  exact (Primrec.list_cons.comp (.const (1,natQ 1))
    (Primrec.list_cons.comp ((Primrec.const 0).pair hc) (.const []))).pair
    ((Primrec.const _).pair ((natQ_pr.comp ht).pair hs))

theorem rational_bounds (q : QCode) :
    (1:ℝ)/2 < val q + (q.2.1+1) ∧ val q + (q.2.1+1) < q.1 + (q.2.1:ℝ) + 2 := by
  have hl : -(q.2.1:ℝ) ≤ val q := by
    rw [val,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q.2.1) (Nat.cast_nonneg q.2.2)]
  have hu : val q ≤ (q.1:ℝ) := by
    rw [val,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q.1) (Nat.cast_nonneg q.2.2)]
  constructor <;> linarith

theorem rationalLabel_good (q : QCode) : Focal.Alg.Good (rationalLabel q) := by
  obtain ⟨hl,hu⟩ := rational_bounds q
  norm_num [Focal.Alg.Good,rationalLabel,Focal.Alg.left,Focal.Alg.right,
    Focal.Alg.low,Focal.Alg.der]
  constructor <;> first | linarith | constructor <;> linarith

def rationalName (q : QCode) := Encodable.encode (rationalLabel q)

theorem rationalName_pr : Primrec rationalName :=
  Primrec.encode.comp rationalLabel_pr

@[simp] theorem rationalName_val (q : QCode) :
    algebraicNames.val (rationalName q) = val q := by
  have hv := rationalLabel_good q
  have he : val q + (q.2.1+1) = Focal.Alg.root (rationalLabel q) := by
    apply hv.unique
    · simpa [Set.mem_Ioo,Focal.Alg.left,Focal.Alg.right,rationalLabel,one_div] using rational_bounds q
    · simp [rationalLabel]
      ring
  change Focal.Alg.real (Focal.Alg.label (rationalName q)) = _
  rw [rationalName,Focal.Alg.label_enc hv,Focal.Alg.real,← he]
  simp [Focal.Alg.shift,rationalLabel]

theorem val_known : algebraicNames.Known val :=
  ⟨_,rationalName_pr.to_comp,rationalName_val⟩

end Plane.Evolution.PolynomialChart.Rational
