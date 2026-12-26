import Plane.TaylorShearDeriv

/-! # A program for the vertical derivative of a component -/
noncomputable section
namespace Plane.Foliate.TaylorShear
open Euler Euler.Net Filter Topology AlgebraicSeries BlowupJet
open Focal.Exact (algebraicNames Known algebraic_range)
open Isolates (Coeff)
open Resolve (Jet GermMap Expansion)

def derivativeGraph : Isolates.Graph := fun p l j c =>
  ∃ b, machine p.unpair.1 l (j + p.unpair.2.unpair.2) b ∧ c.2 = c.1 ∧
    algebraicNames.val c.1 = ((j+1).ascFactorial p.unpair.2.unpair.2:ℝ) *
      algebraicNames.val (if p.unpair.2.unpair.1 = 0 then b.1 else b.2)

theorem derivativeGraph_re : Isolates.Enumerable derivativeGraph := by
  unfold Isolates.Enumerable derivativeGraph
  apply enum_exists
  have hx := Primrec.fst (α := ℕ × ℕ × ℕ × Coeff) (β := Coeff)
  have hy := Primrec.snd.comp hx
  have hz := Primrec.snd.comp hy
  have hj := Primrec.fst.comp hz
  have hc := Primrec.snd.comp hz
  have hp := Primrec.unpair.comp (Primrec.fst.comp hx)
  have hu := Primrec.unpair.comp (Primrec.snd.comp hp)
  have hn := Primrec.nat_add.comp hj (Primrec.snd.comp hu)
  have hg := machine_re
  unfold Isolates.Enumerable at hg
  apply both (Euler.pre hg ((Primrec.fst.comp hp).pair ((Primrec.fst.comp hy).pair (hn.pair .snd))))
  apply both (Primrec.eq.comp (Primrec.snd.comp hc) (Primrec.fst.comp hc)).computablePred.to_re
  apply (Known.code algebraicNames (Primrec.fst.comp hc)).eq_re
  simp only [Nat.ascFactorial_eq_div]
  have hf := Primrec.nat_div.comp (Taylor.factorial_pr.comp hn) (Taylor.factorial_pr.comp hj)
  apply (Known.nat algebraicNames hf).mul
  exact Known.code _ (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hu) (.const 0))
    (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))

def deriv (h : ℕ) (i : Fin 2) (n : ℕ) :=
  compile derivativeGraph_re (Nat.pair h (Nat.pair i.val n))

theorem deriv_pr {α : Type} [Primcodable α] {h n : α → ℕ} {i : α → Fin 2}
    (hh : Primrec h) (hi : Primrec i) (hn : Primrec n) :
    Primrec (fun z => deriv (h z) (i z) (n z)) :=
  (compile_pr derivativeGraph_re).comp
    (Primrec₂.natPair.comp hh (Primrec₂.natPair.comp (Primrec.fin_val.comp hi) hn))

variable {h n m : ℕ} {i : Fin 2} {B J : Jet} {H : GermMap} {ψ : ℝ → ℝ}

theorem deriv_coeff (hh : Coefficients machine h B) (hb : Expansion B H)
    (hj : Expansion J (vertical H i n)) :
    Coefficients machine (deriv h i n) J := by
  apply (BlowupJet.recode derivativeGraph_re).mpr
  constructor
  · intro l j
    obtain ⟨b,hu⟩ := hh.get l (j+n)
    let d := if i.val = 0 then b.1 else b.2
    have hd : IsAlgebraic ℚ (algebraicNames.val d) := (algebraic_range _).mp ⟨d,rfl⟩
    obtain ⟨a,ha⟩ := (algebraic_range _).mpr
      ((isAlgebraic_natCast ((j+1).ascFactorial n)).mul hd)
    simp only [derivativeGraph,Nat.unpair_pair]
    exact ⟨(a,a),b,hu,rfl,ha⟩
  intro l j c hc
  simp only [derivativeGraph,Nat.unpair_pair] at hc
  obtain ⟨b,hu,he,ha⟩ := hc
  have h' := congrFun (hh.exactCoeff _ _ _ hu) i
  funext k
  rw [vertical_coeff hb hj,← h']
  fin_cases i <;> fin_cases k <;> simpa [vector,he] using ha

theorem implicit_data (hh : Coefficients machine h B) (hb : Expansion B H)
    (hm : 0 < m) (hi : B (0,m) i ≠ 0) (hs : Solves H i m ψ) :
    ∃ J G, Coefficients machine (deriv h i (m-1)) J ∧ Expansion J G ∧
      J (0,1) 1 ≠ 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ), G ![x,ψ x] 1 = 0 := by
  obtain ⟨J,hJ⟩ := BlowupLift.Taylor.of_analytic (vertical_analytic hb i (m-1))
  refine ⟨J,_,deriv_coeff hh hb hJ,hJ,?_,hs⟩
  rw [vertical_coeff hb hJ,show 1 + (m-1) = m by omega]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos _ _).ne') hi

end Plane.Foliate.TaylorShear
