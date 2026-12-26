import Plane.PoleDecidePoint

/-!
# Searching for a nonzero algebraic equilibrium

The search evaluates the input field exactly at all pairs of real
algebraic numbers. The existence of an algebraic witness for a real
equilibrium is separated from this effective step.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart.Rational
open Euler Finset
open Focal.Exact (Known algebraicNames algebraic_range)

variable {α : Type} [Primcodable α] {e i j : α → ℕ} {x y : α → ℝ}

theorem coeff_known (he : Primrec e) (hj : Primrec j) (hi : Primrec i) (k : Fin 2) :
    algebraicNames.Known (fun a => Disk.vec (coeff (e a) (j a) (i a)) k) := by
  have hp := Net.unpack_pr.comp (codes.index_pr.comp (he.pair (hj.pair hi)))
  fin_cases k
  · exact val_known.comp (Primrec.fst.comp hp)
  · exact val_known.comp (Primrec.snd.comp hp)

theorem polynomial_known (he : Primrec e) (hx : algebraicNames.Known x)
    (hy : algebraicNames.Known y) (k : Fin 2) :
    algebraicNames.Known (fun a => Disk.vec (polynomial (e a) ⟨x a,y a⟩) k) := by
  have h : algebraicNames.Known (fun a =>
      ∑ n ∈ range (degree (e a)), ∑ i ∈ range (1+n+1),
        x a ^ i * y a ^ (1+n-i) * Disk.vec (coeff (e a) (1+n) i) k) := by
    apply Known.sum (codes.degree_pr.comp he)
    apply Known.sum (Primrec.succ.comp (Primrec.nat_add.comp (.const 1) .snd))
    have ha := Primrec.fst.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
    have hj := Primrec.nat_add.comp (.const 1)
      (Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ)))
    exact (((hx.comp ha).pow .snd).mul
      ((hy.comp ha).pow (Primrec.nat_sub.comp hj .snd))).mul
        (coeff_known (he.comp ha) hj .snd k)
  fin_cases k <;> simpa only [polynomial,raw,forms,Disk.shift_sum,Fin.zero_eta,Fin.mk_one,Disk.vec_zero,Disk.vec_one,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.re_sum,Complex.im_sum] using h

theorem equilibrium_re (he : Primrec e) (hx : algebraicNames.Known x)
    (hy : algebraicNames.Known y) :
    REPred (fun a => (⟨x a,y a⟩ : ℂ) ≠ 0 ∧ polynomial (e a) ⟨x a,y a⟩ = 0) := by
  have hn := (Known.zero _).lt_re ((hx.pow (.const 2)).add (hy.pow (.const 2)))
  have hz (k : Fin 2) := (polynomial_known he hx hy k).eq_re (Known.zero _)
  apply (both hn (both (hz 0) (hz 1))).of_eq
  intro a
  apply and_congr
  · rw [← norm_ne_zero_iff,← sq_pos_iff,Complex.sq_norm,
      Complex.normSq_apply,pow_two,pow_two]
  · exact ⟨fun h => Complex.ext h.1 h.2,fun h => by simp [h]⟩

def AlgebraicPoint (e : ℕ) :=
  ∃ z : ℂ, z ≠ 0 ∧ polynomial e z = 0 ∧ IsAlgebraic ℚ z.re ∧ IsAlgebraic ℚ z.im

theorem algebraic_point_re : REPred AlgebraicPoint := by
  let P (e : ℕ) (v : ℕ × ℕ) :=
    let z : ℂ := ⟨algebraicNames.val v.1,algebraicNames.val v.2⟩
    z ≠ 0 ∧ polynomial e z = 0
  have h : REPred (fun p : ℕ × ℕ × ℕ => P p.1 p.2) :=
    equilibrium_re .fst (Known.code _ (Primrec.fst.comp .snd))
      (Known.code _ (Primrec.snd.comp .snd))
  apply (enum_exists (P := P) h).of_eq
  intro e
  constructor
  · rintro ⟨v,hn,hz⟩
    exact ⟨_,hn,hz,(algebraic_range _).mp ⟨v.1,rfl⟩,(algebraic_range _).mp ⟨v.2,rfl⟩⟩
  · rintro ⟨z,hn,hz,hx,hy⟩
    obtain ⟨a,ha⟩ := (algebraic_range _).mpr hx
    obtain ⟨b,hb⟩ := (algebraic_range _).mpr hy
    exact ⟨(a,b),by simpa [P,ha,hb] using And.intro hn hz⟩

theorem not_unique_re
    (h : ∀ e, (∃ z : ℂ, z ≠ 0 ∧ polynomial e z = 0) → AlgebraicPoint e) :
    REPred (fun e => ¬ Unique (degree e) (coeff e)) := by
  apply algebraic_point_re.of_eq
  intro e
  constructor
  · rintro ⟨z,hn,hz,_⟩ hu
    exact hu z hn hz
  · intro hn
    apply h
    unfold Unique at hn
    push Not at hn
    exact hn

end Plane.Evolution.PolynomialChart.Rational
