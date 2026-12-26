import Plane.AlgebraicMonodromy
import Plane.PolynomialSeries

/-! # Fixed-degree predictions from a finite table of algebraic numbers -/

noncomputable section
namespace Plane.AlgebraicSeries
open Evolution.PolynomialChart ChooseRay Return.Predictor LocalFlow Euler.Net Filter

def tableField (d e : ℕ) := raw d (polynomialTable e)

theorem table_names (d : ℕ) :
    Nonempty (Names (fun i => Monodromic (tableField d i))
      (fun i => original d (polynomialTable i)) (fun i => negative d (polynomialTable i))
      (tableField d)) := by
  obtain ⟨P,hP⟩ := polynomial_table d
  obtain ⟨s⟩ := probe (F := tableField d) (D := fun _ => True) P (fun i _ => hP i)
  apply names_of_system (P := P) (fun i _ => hP i) _ _ _ (fun _ h => h)
  · exact ⟨s.o,id,Primrec.id,fun i _ _ => ⟨s.valid i trivial,
      evolution_solves (raw_regular _ _) (raw_zero _ _)⟩⟩
  · exact fun _ _ => reverses (raw_regular _ _) (raw_zero _ _)
  · exact fun _ _ => evolution_solves (raw_regular _ _).neg (by simp [raw_zero])

def TablePrediction (d B : ℕ) :=
  ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, Monodromic (tableField d e) →
    (∀ᶠ n in atTop, Correct (ODE.LS (tableField d e)) (ODE.LAS (tableField d e)) (G e n)) ∧
    (Changes (G e)).Finite ∧ (Changes (G e)).ncard ≤ 1 + B

theorem table_prediction {d B : ℕ} (hp : DegreePrediction d B) : TablePrediction d B := by
  obtain ⟨h⟩ := table_names d
  obtain ⟨G,hG,hc⟩ := h.polynomial hp
  refine ⟨G,hG,fun i hi => ?_⟩
  obtain ⟨ht,hb⟩ := hc i hi
  have hr : ODE.Realizes (original d (polynomialTable i)) (tableField d i) :=
    realizes_lip (raw_regular _ _).locallyLipschitz (raw_zero _ _)
  exact ⟨by simpa only [Correct,hr.ls,hr.las] using ht,hb⟩

theorem table_uniform (u : Hilbert16.ODE.Uniform) (d : ℕ) : ∃ B, TablePrediction d B := by
  obtain ⟨B,hp⟩ := polynomial_predictions u d
  exact ⟨B,table_prediction hp⟩

end Plane.AlgebraicSeries
