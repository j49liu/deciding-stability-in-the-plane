import Plane.TaylorShearCode
import Plane.TaylorShearGraph
import Plane.ShearArc

/-!
# Straightening a graph supplied by Taylor coefficients

The implicit equation is the vertical derivative of order m − 1 of
one component of H. Its Taylor program and that of F suffice to name
the shear of F. The compiler needs no radius of convergence.
-/
noncomputable section
namespace Plane.Foliate.TaylorShear
open Euler.Net Filter Topology AlgebraicSeries BlowupJet
open Resolve (Jet GermMap Expansion)

def recode (e h : ℕ) (i : Fin 2) (m : ℕ) :=
  compile (graph_re machine_re) (Nat.pair e (deriv h i (m-1)))

theorem recode_pr {α : Type} [Primcodable α] {e h m : α → ℕ} {i : α → Fin 2}
    (he : Primrec e) (hh : Primrec h) (hi : Primrec i) (hm : Primrec m) :
    Primrec (fun z => recode (e z) (h z) (i z) (m z)) :=
  (compile_pr (graph_re machine_re)).comp (Primrec₂.natPair.comp he
    (deriv_pr hh hi (Primrec.nat_sub.comp hm (.const 1))))

variable {e h m : ℕ} {i : Fin 2} {A B J : Jet} {F H : GermMap} {ψ : ℝ → ℝ}

theorem solve_jet (hb : Expansion B H) (hm : 0 < m) (hi : B (0,m) i ≠ 0)
    (hz : B (0,m-1) i = 0) : ∃ ψ, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧ Solves H i m ψ := by
  apply solve hb hm hi
  rw [hb.axis_deriv,hz,mul_zero]

theorem coefficients (he : Coefficients machine e A) (hf : Expansion A F)
    (hh : Coefficients machine h B) (hb : Expansion B H)
    (hm : 0 < m) (hi : B (0,m) i ≠ 0)
    (ha : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) (hs : Solves H i m ψ)
    (hj : Expansion J (sheared F ψ)) :
    Coefficients machine (recode e h i m) J := by
  have hu : Implicit machine (deriv h i (m-1)) ψ :=
    ⟨ha,hz,implicit_data hh hb hm hi hs⟩
  exact (BlowupJet.recode (graph_re machine_re)).mpr (graph_coeff he hf hu hj)

theorem straighten (he : Coefficients machine e A) (hf : Expansion A F)
    (hh : Coefficients machine h B) (hb : Expansion B H)
    (hm : 0 < m) (hi : B (0,m) i ≠ 0) (hz : B (0,m-1) i = 0) :
    ∃ ψ, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧ Solves H i m ψ ∧
      ∃ J, Coefficients machine (recode e h i m) J ∧ Expansion J (sheared F ψ) := by
  obtain ⟨ψ,ha,h₀,hs⟩ := solve_jet hb hm hi hz
  obtain ⟨J,hj⟩ := BlowupLift.Taylor.of_analytic (sheared_analytic hf.analytic ha h₀)
  exact ⟨ψ,ha,h₀,hs,J,coefficients he hf hh hb hm hi ha h₀ hs hj,hj⟩

end Plane.Foliate.TaylorShear
