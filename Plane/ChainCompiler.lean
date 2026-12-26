import Plane.ChainGerm
import Plane.ChainGridRE
import Plane.FoliateStability

/-!
# Stability decisions on finite Noetherian input data

The procedure reads a finite table of generator values and polynomial
partial derivatives together with the two output polynomials. Neither
a coefficient oracle nor a convergence radius is part of this table.
-/
noncomputable section
namespace Plane.Chain
open Euler.Net AlgebraicSeries Search Foliate
open Focal.Exact (algebraic_range)

variable {e : ℕ} {A : Resolve.Jet} {F : Pt → Pt}

theorem Samples.algebraic (h : Samples e A) (i j : ℕ) (k : Fin 2) :
    IsAlgebraic ℚ (A (i,j) k) := by
  let n := i+j
  have hs (s : ℕ) : IsAlgebraic ℚ (∑ l ∈ Finset.range (n+1), (s:ℝ)^l * A (n-l,l) k) := by
    obtain ⟨f,_,hf⟩ := sample_known (α := ℕ) (.const e) (.const s) k (.const n)
    have hv : IsAlgebraic ℚ (sample e s k n) := (algebraic_range _).mp ⟨f 0,hf 0⟩
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [← mul_div_cancel_left₀ (∑ l ∈ Finset.range (n+1), (s:ℝ)^l * A (n-l,l) k) hn,← h]
    apply mem_algebraicClosure_iff.mp
    exact (algebraicClosure ℚ ℝ).div_mem (mem_algebraicClosure_iff.mpr hv)
      (mem_algebraicClosure_iff.mpr (isAlgebraic_natCast _))
  simpa [n] using interpolate n (fun l => A (n-l,l) k) hs j (by unfold n; omega)

theorem Represents.coefficients (h : Represents e F) :
    ∃ A, Coefficients graph e A ∧ Resolve.Expansion A F := by
  obtain ⟨A,hf⟩ := BlowupLift.Taylor.of_analytic h.analytic
  have hs := h.samples hf
  exact ⟨A,hs.coefficients hs.algebraic,hf⟩

theorem Represents.compile (h : Represents e F) (hz : F 0 = 0) :
    ∃ A, Guess.Untailed graph e A F := by
  obtain ⟨A,hc,he⟩ := h.coefficients
  exact ⟨_,hc,hz,he⟩

variable {D : ℕ → Prop} {V : ℕ → ℂ → ℂ}

def Input (e : ℕ) (X : ℂ → ℂ) := Represents e (pointField X) ∧ X 0 = 0

theorem compile (h : ∀ e, D e → Input e (V e)) :
    ∀ e, D e → ∃ A, Guess.Untailed graph e A (pointField (V e)) :=
  fun e he => (h e he).1.compile (by simp [pointField,(h e he).2])

theorem characteristics (h : ∀ e, D e → Input e (V e))
    (hi : ∀ e, D e → Cycle.Isolated (V e)) :
    DecidesOn D (fun e => Characteristic (-V e)) ∧
      DecidesOn D (fun e => Characteristic (V e)) :=
  Guess.characteristic graph_re (compile h) hi

theorem off_monodromy (h : ∀ e, D e → Input e (V e))
    (hi : ∀ e, D e → Cycle.Isolated (V e))
    (hm : ∀ e, D e → ¬ Monodromic (V e)) :
    DecidesOn D (fun e => ODE.LS (V e)) ∧ DecidesOn D (fun e => ODE.LAS (V e)) :=
  Guess.off_monodromy graph_re (compile h) hi hm

theorem local_attraction (h : ∀ e, D e → Input e (V e))
    (hl : ∀ e, D e → LocallyLipschitz (V e)) (ht : ∀ e, D e → Attraction (V e)) :
    DecidesOn D (fun e => ODE.LS (V e)) ∧ DecidesOn D (fun e => ODE.LAS (V e)) :=
  Guess.local_attraction graph_re (compile h) hl ht

theorem global_attraction (h : ∀ e, D e → Input e (V e))
    (hl : ∀ e, D e → LocallyLipschitz (V e)) (ht : ∀ e, D e → GlobalAttraction (V e)) :
    DecidesOn D (fun e => ODE.LS (V e)) ∧ DecidesOn D (fun e => ODE.LAS (V e)) ∧
      DecidesOn D (fun e => ODE.GAS (V e)) :=
  Guess.global_attraction graph_re (compile h) hl ht

end Plane.Chain
