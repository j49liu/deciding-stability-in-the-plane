import Plane.SineSeriesBase

/-! # Rational Taylor coefficients under multiplication, powers and sine

The rectangle below a multi-index fits in a single initial segment of
the natural pairing order. A finite triangular table therefore computes
arbitrary powers with primitive recursion.
-/
noncomputable section
namespace Plane.SineSeries
open Finset Jet Scalar.Numeric
open AlgebraicSeries (Index)

def Rational (A : ℕ → Coeff) :=
  Exact (fun p : ℕ × Index => (A p.1 p.2:ℂ))

private def conv (u v : Index → ℂ) (p : Index) :=
  ∑ i ∈ range (p.1+1), ∑ j ∈ range (p.2+1), u (i,j) * v (p.1-i,p.2-j)

private theorem exact_conv {α : Type} [Primcodable α] {u v : α → Index → ℂ}
    (hu : Exact (fun p : α × Index => u p.1 p.2))
    (hv : Exact (fun p : α × Index => v p.1 p.2)) :
    Exact (fun p : α × Index => conv (u p.1) (v p.1) p.2) := by
  unfold conv
  refine Exact.sum (Primrec.succ.comp (Primrec.fst.comp .snd))
    (Exact.sum (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp .fst))) ?_)
  have h := Primrec.fst (α := (α × Index) × ℕ) (β := ℕ)
  have ha := Primrec.fst.comp (Primrec.fst.comp h)
  have hp := Primrec.snd.comp (Primrec.fst.comp h)
  have hi := Primrec.snd.comp h
  exact (hu.comp (ha.pair (hi.pair .snd))).mul
    (hv.comp (ha.pair ((Primrec.nat_sub.comp (Primrec.fst.comp hp) hi).pair
      (Primrec.nat_sub.comp (Primrec.snd.comp hp) .snd))))

private theorem pair_le {i j n : ℕ} (hi : i ≤ n.unpair.1) (hj : j ≤ n.unpair.2) :
    Nat.pair i j ≤ n := by
  have h₁ : Monotone (fun k => Nat.pair k j) :=
    (show StrictMono (fun k => Nat.pair k j) from fun _ _ => Nat.pair_lt_pair_left _).monotone
  have h₂ : Monotone (Nat.pair n.unpair.1) :=
    (show StrictMono (Nat.pair n.unpair.1) from fun _ _ => Nat.pair_lt_pair_right _).monotone
  exact ((h₁ hi).trans (h₂ hj)).trans_eq (Nat.pair_unpair n)

variable {A B : ℕ → Coeff}

theorem Rational.atom_of {c : ℕ → ℝ} (h : Exact (fun e => (c e:ℂ))) (p : Index) :
    Rational (fun e => atom p (c e)) := by
  simp only [Rational,atom,apply_ite Complex.ofReal,Complex.ofReal_zero]
  exact Exact.branch (Primrec.eq.comp .snd (.const p)) (h.comp .fst) Exact.zero

theorem Rational.plus (ha : Rational A) (hb : Rational B) :
    Rational (fun e => A e + B e) := by
  unfold Rational at *
  simp only [Pi.add_apply,Complex.ofReal_add]
  exact ha.add hb

theorem Rational.product (ha : Rational A) (hb : Rational B) :
    Rational (fun e => times (A e) (B e)) := by
  have h := exact_conv (u := fun e p => (A e p:ℂ)) (v := fun e p => (B e p:ℂ)) ha hb
  simpa only [Rational,conv,times,Complex.ofReal_sum,Complex.ofReal_mul] using h

theorem Rational.powers (h : Rational A) :
    Exact (fun p : (ℕ × ℕ) × Index => (power (A p.1.1) p.1.2 p.2:ℂ)) := by
  let V (e m n : ℕ) : ℂ := power (A e) m n.unpair
  let U (p : ℕ × ℕ × List QCode) (q : Index) := table p.2.2 (Nat.pair q.1 q.2)
  let W (p : ℕ × ℕ × List QCode) (q : Index) := (A p.1 q:ℂ)
  have hu : Exact (fun p : (ℕ × ℕ × List QCode) × Index => U p.1 p.2) :=
    Exact.get (Primrec.snd.comp (Primrec.snd.comp .fst)) (Primrec.encode.comp .snd)
  unfold Rational at h
  have hw : Exact (fun p : (ℕ × ℕ × List QCode) × Index => W p.1 p.2) :=
    h.comp ((Primrec.fst.comp .fst).pair .snd)
  have he : Exact (fun p : (ℕ × ℕ) × ℕ => V p.1.1 p.1.2 p.2) := by
    refine tabulate V ?_ (fun p => conv (U p.1) (W p.1) p.2.unpair)
      ((exact_conv (u := U) (v := W) hu hw).comp
        (u := fun p : (ℕ × ℕ × List QCode) × ℕ => (p.1,p.2.unpair))
        (Primrec.fst.pair (Primrec.unpair.comp .snd))) ?_
    · simp only [V,power,atom,apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_one]
      exact Exact.branch (Primrec.eq.comp (Primrec.unpair.comp .snd) (.const _)) Exact.one Exact.zero
    intro e m l n hl
    simp only [conv,V,power,times,U,W,Complex.ofReal_sum,Complex.ofReal_mul]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [hl _ (pair_le (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)))]
    simp only [V,Nat.unpair_pair]
  simpa only [V,Nat.unpair_pair] using! he.comp
    (u := fun p : (ℕ × ℕ) × Index => (p.1,Nat.pair p.2.1 p.2.2))
    (Primrec.fst.pair (Primrec.encode.comp .snd))

theorem Rational.sine_of (h : Rational A) : Rational (fun e => sine (A e)) := by
  simp only [Rational,sine,Complex.ofReal_sum,Complex.ofReal_inv,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_natCast,div_eq_mul_inv]
  refine Exact.sum (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.fst.comp .snd)
    (Primrec.snd.comp .snd))) ?_
  have hm := Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
    (Primrec.snd (α := ℕ × Index) (β := ℕ)))
  have hv := h.powers.comp (((Primrec.fst.comp .fst).pair hm).pair (Primrec.snd.comp .fst))
  exact ((Exact.one.neg.pow .snd).mul hv).mul (Exact.nat (Taylor.factorial_pr.comp hm)).inv

end Plane.SineSeries
