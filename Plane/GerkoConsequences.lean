import Plane.GerkoSection
import Plane.GerkoBridge
import Plane.AnalyticEvolution

/-!
# Two consequences of the degree-uniform bound

The same numerical bound works for every family of a given degree.
The predictor uses only strict sign tests, so it never needs to know the bound.
-/

namespace Plane.Return.Predictor
open Set Filter Topology Scalar Evolution.PolynomialChart

def DegreePrediction (d B : ℕ) : Prop :=
  ∀ (C : ℕ → ℕ → ℕ → ℂ) (D : ℕ → Prop) (P : ℕ → ℝ → ℝ) (a : ℕ → ℝ),
    (∀ e, D e → AnalyticSection (original d (C e)) (P e) (a e)) →
    ∀ L R : ℕ → ℕ → Prop, Enumerable L → Enumerable R →
    (∀ e, D e → ∀ j, L e j ↔ P e (sample (a e) j) < sample (a e) j) →
    (∀ e, D e → ∀ j, R e j ↔ sample (a e) j < P e (sample (a e) j)) →
    ∃ G : ℕ → ℕ → Bool × Bool, Primrec₂ G ∧ ∀ e, D e →
      (∀ᶠ n in atTop, Correct (original d (C e)).LS (original d (C e)).LAS (G e n)) ∧
      (Changes (G e)).Finite ∧ (Changes (G e)).ncard ≤ 1 + B

theorem degree_predictions {d B : ℕ} (hB : ∀ C, (realCycles d C).encard ≤ B) :
    DegreePrediction d B := by
  intro C D P a s L R hl hr hin hout
  have hd (e : ℕ) (he : D e) := (s e he).polynomial_count (hB (C e))
  obtain ⟨G,hG,h⟩ := flow_predictions (fun e => original d (C e)) D P a (fun e => sample (a e))
    (fun e he => (s e he).toSection) (fun e he => sample_interval (s e he).germ.radius)
    (fun e he => sample_smaller (s e he).germ.radius) (fun e _ => sample_zero _)
    (fun e he => (hd e he).imp_right (fun h => (s e he).germ.no_small_fixed h.1))
    hl hr hin hout
  refine ⟨G,hG,fun e he => ?_⟩
  obtain ⟨ht,hr'⟩ := h e he
  obtain ⟨hc,hn⟩ := hr' ((hd e he).imp_right And.left)
  refine ⟨ht,hc,hn.trans (Nat.add_le_add_left ?_ _)⟩
  rcases hd e he with h'|⟨hfin,hle⟩
  · have hnone : Crossing (P e) (a e) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro r hcr
      obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hcr.2.1 _ isOpen_Ioo hcr.1.1
      exact (show P e y < y from hy').ne (h' y hy)
    simp [hnone]
  exact (ncard_le_ncard (fun _ h => h.1) hfin).trans hle

theorem polynomial_predictions (h : Hilbert16.ODE.Uniform) (d : ℕ) :
    ∃ B, DegreePrediction d B := by
  obtain ⟨B,hB⟩ := raw_cycle_bound h d
  exact ⟨B,degree_predictions hB⟩

end Plane.Return.Predictor

namespace Plane.Evolution.PolynomialChart

theorem polynomial_annulus (hU : Hilbert16.ODE.Uniform) (d : ℕ) (C : ℕ → ℕ → ℂ)
    (h : Class d C) :
    (∀ x, x ≠ 0 → (original d C).Returns x) ∨
    (((forward d C).Cycle '' (forward d C).Cycles).Finite ∧
      ∀ x ∈ (forward d C).Cycles, (forward d C).IsolatedCycle x) :=
  annulus_of_finite d C h (isolated_finite hU d C h.1)

end Plane.Evolution.PolynomialChart
