import Plane.PoleRays
import Plane.Orientation

/-!
# Effective consequences for a coded family of polynomial fields

Two effective inputs remain explicit. They are the class test at the
two poles and semidecision of strict entry of the closed unit disk for
the scaled flow. The cycle predicate on arbitrary inputs excludes
stationary trajectories at all equilibria.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart
open Plane.Transverse Plane.Search Plane.Orientation

/-- Points with zero velocity are excluded from this predicate. -/
def HasPeriod (d : ℕ) (C : ℕ → ℕ → ℂ) :=
  ∃ z, raw d C z ≠ 0 ∧ (original d C).Returns z

theorem hasPeriod_iff {d : ℕ} {C : ℕ → ℕ → ℂ} (h : Unique d C) :
    HasPeriod d C ↔ ¬ (forward d C).Acyclic := by
  rw [← acyclic]
  unfold HasPeriod Acyclic
  push Not
  exact exists_congr fun z => and_congr_left' ⟨fun hn he =>
    hn (by rw [he,raw_zero]),h z⟩

theorem hasPeriod_not_gas {d : ℕ} {C : ℕ → ℕ → ℂ} (h : HasPeriod d C) :
    ¬ (original d C).GAS := by
  obtain ⟨z,hz,hr⟩ := h
  exact fun hg => hg.acyclic z (fun he => hz (by rw [he,raw_zero])) hr

structure Family where
  degree : ℕ → ℕ
  coeff : ℕ → ℕ → ℕ → ℂ
  neg : ℕ → ℕ
  neg_computable : Computable neg
  neg_degree : ∀ i, degree (neg i) = degree i
  neg_field : ∀ i, raw (degree (neg i)) (coeff (neg i)) = -raw (degree i) (coeff i)
  test : ComputablePred fun i => Class (degree i) (coeff i)
  entry : REPred fun i => ∃ n : ℕ, (forward (degree i) (coeff i)).Enters 1 1 (n+1)

namespace Family
variable (A : Family)

def scaled (i : ℕ) := forward (A.degree i) (A.coeff i)
def admissible (i : ℕ) := Class (A.degree i) (A.coeff i)
def gas (i : ℕ) := (original (A.degree i) (A.coeff i)).GAS
def periodic (i : ℕ) := HasPeriod (A.degree i) (A.coeff i)
def restricted (i : ℕ) := A.admissible i ∧ A.periodic i

theorem neg_scaled (i : ℕ) : A.scaled (A.neg i) = backward (A.degree i) (A.coeff i) := by
  have he : field (A.degree (A.neg i)) (A.coeff (A.neg i)) =
      -field (A.degree i) (A.coeff i) := by
    funext z
    change speed _ z • raw _ _ z = -(speed _ z • raw _ _ z)
    rw [A.neg_field,A.neg_degree,Pi.neg_apply,smul_neg]
  unfold scaled forward backward
  congr 1

def data : Plane.Orientation.Data A.scaled where
  neg := A.neg
  computable_neg := A.neg_computable
  C := A.admissible
  test := A.test
  necessary i hi := necessary _ _ hi
  reversible i _ := by rw [A.neg_scaled]; exact reverse _ _
  complete i _ := by rw [A.neg_scaled]; exact ⟨complete_forward _ _,complete_backward _ _⟩
  circuits i hi := by rw [A.neg_scaled]; exact no_circuit _ _ hi
  sections i hi := by rw [A.neg_scaled]; exact sections _ _ hi.1
  entry := A.entry

theorem classification :
    DecidesOn (fun i => ¬ A.periodic i) A.gas ∧
    Relative A.gas A.restricted ∧ Relative A.restricted A.gas ∧
    ∃ P, REPred P ∧ ∀ i, ¬ A.gas i ↔ P i ∨ A.periodic i := by
  let D := A.data
  have eg : A.gas = (fun i => (A.scaled i).GAS) :=
    funext fun i => propext (retiming _ _).1.gas
  have ep : A.restricted = D.cycle := by
    funext i
    exact propext (and_congr_right fun h => hasPeriod_iff h.1)
  have hp (i : ℕ) (hi : ¬ A.periodic i) : ¬ D.cycle i := by
    rw [← ep]
    exact fun h => hi h.2
  refine ⟨?_,by rw [eg,ep]; exact D.gas_from_cycle,by rw [eg,ep]; exact D.cycle_from_gas,
    D.no,D.no_re,?_⟩
  · rw [eg]
    exact race D.yes_re D.no_re fun i hi => D.answers i (hp i hi)
  · intro i
    refine ⟨fun h => or_iff_not_imp_right.mpr fun hi =>
      (D.answers i (hp i hi)).2.mpr (by rwa [eg] at h),?_⟩
    rintro (h|h)
    · rw [eg]
      exact fun hg => D.rejects i hg h
    · exact hasPeriod_not_gas h

end Family
end Plane.Evolution.PolynomialChart
