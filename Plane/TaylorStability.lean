import Plane.TaylorArmTest
import Plane.ProjectPolynomialGerm

/-! # Stability at nonisolated equilibria from convergent Taylor programs -/
noncomputable section
namespace Plane.AlgebraicSeries.Guess
open Euler.Net Filter Topology Foliate
open Jump (Semi)
variable {g : Isolates.Graph} {D : ℕ → Prop} {V : ℕ → ℂ → ℂ}

theorem arm_semi (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e))) (z : Bool) :
    Upper Semi D (fun e => answer z (Sector.ArmTest (V e))) := by
  have ht := (TaylorArm.attempt_semi z).pre (BlowupJet.compile_pr hg)
  have hu : Semi (fun e => if z then HasEntry g e ∧ TaylorArm.attempt z (BlowupJet.compile hg e)
      else ¬ HasEntry g e ∨ TaylorArm.attempt z (BlowupJet.compile hg e)) := by
    cases z
    · exact (Semi.of_not_re (hasEntry_re hg)).either ht
    exact (Semi.of_re (hasEntry_re hg)).both ht
  refine ⟨_,hu,fun e he => ?_⟩
  obtain ⟨A,hA⟩ := h e he
  rw [hasEntry_iff hA.toCoefficients]
  by_cases hn : A = 0
  · subst A
    have hx : ¬ Sector.ArmTest (V e) := fun ht =>
      ht.nonzero (Chain.Arm.point_zero.mp (Chain.zero_expansion.mp hA.represents))
    cases z <;> simp [answer,hx]
  obtain ⟨hz,ha⟩ := analytic_data h
  have hm := TaylorArm.attempt_iff ((BlowupJet.recode hg).mpr hA.toCoefficients)
    hA.represents (ha e he) (hz e he) hn z
  cases z <;> simp [hn,hm]

theorem arm_test (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e))) :
    Test D (fun e => Sector.ArmTest (V e)) :=
  Jump.test (arm_semi hg h true) (arm_semi hg h false)

/-- Both answers have finite certificates relative to the same halting oracle. -/
theorem nonisolated_oracle (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (hi : ∀ e, D e → ¬ Cycle.Isolated (V e)) :
    Upper Semi D (fun e => ODE.LS (V e)) ∧ Upper Semi D (fun e => ¬ ODE.LS (V e)) := by
  obtain ⟨hz,ha⟩ := analytic_data h
  have hc := characteristic_semi (V := fun i => -V i) (reverseGraph_re hg) (time_reversal h)
  obtain ⟨Y,hY,hy⟩ := hc false
  obtain ⟨N,hN,hn⟩ := hc true
  obtain ⟨B,hB,hb⟩ := arm_semi hg h false
  obtain ⟨C,hC,hc'⟩ := arm_semi hg h true
  constructor
  · refine ⟨_,hY.both hB,fun e he => ?_⟩
    rw [hy e he,hb e he]
    exact (Sector.stable (ha e he) (hz e he) (hi e he)).symm
  refine ⟨_,hN.either hC,fun e he => ?_⟩
  rw [hn e he,hc' e he]
  exact (Sector.instability (ha e he) (hz e he) (hi e he)).symm

theorem nonisolated_test (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (hi : ∀ e, D e → ¬ Cycle.Isolated (V e)) : Test D (fun e => ODE.LS (V e)) :=
  Jump.test (nonisolated_oracle hg h hi).1 (nonisolated_oracle hg h hi).2

theorem all_predictions (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (hn : Nonaccumulation) : Predictions D V :=
  predictions_of_arms hg h
    (nonisolated_test hg (fun e he => h e he.1) (fun _ he => he.2)) hn

theorem all_polynomial_germs (u : Hilbert16.ODE.Uniform) (hg : Isolates.Enumerable g)
    (h : ∀ e, D e → ∃ A, Untailed g e A (pointField (V e)))
    (hp : ∀ e, D e → PolynomialAtZero (V e)) : Predictions D V := by
  apply split (test_of_re (isolation hg h))
  · exact polynomial_isolated u hg (fun i hi => h i hi.1)
      (fun _ hi => hi.2) (fun i hi => hp i hi.1)
  obtain ⟨T,hT,ht⟩ := nonisolated_test (D := fun i => D i ∧ ¬ Cycle.Isolated (V i))
    hg (fun e he => h e he.1) (fun _ he => he.2)
  refine ⟨fun i n => (T i n,false),Primrec.pair hT (.const false),fun i hi => ?_⟩
  obtain ⟨A,hA⟩ := h i hi.1
  filter_upwards [ht i hi] with n hn
  exact ⟨hn,by simp [hA.cases.1 hi.2]⟩

end Plane.AlgebraicSeries.Guess
