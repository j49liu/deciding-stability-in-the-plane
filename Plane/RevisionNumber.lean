import Plane.NestedDefs
import Plane.PolynomialMonodromy

/-!
# Counting only nested cycles with a change of return sign

A certificate for one member consists of a transverse first return
and a fixed point in the closures of both strict sign regions.
Different members may use different sections.
-/
noncomputable section
namespace Plane.Return.Predictor
open Set Filter Topology Evolution.PolynomialChart
local notation "L" => Complex.equivRealProdCLM

variable {d B : ℕ} {C : ℕ → ℕ → ℂ} {P : ℝ → ℝ} {a r : ℝ}

def Changing (d : ℕ) (C : ℕ → ℕ → ℂ) (A : Set ℂ) :=
  ∃ (P : ℝ → ℝ) (a : ℝ) (S : AnalyticSection (original d C) P a) (r : ℝ),
    S.ray = Slit.pt 1 ∧ (raw d C (S.ray r)).im ≠ 0 ∧ r ∈ Crossing P a ∧
      A = orbit (original d C) (S.ray r)

theorem Changing.cycle {A : Set ℂ} (h : Changing d C A) : L '' A ∈ realCycles d C := by
  obtain ⟨P,a,s,r,_,_,hr,rfl⟩ := h
  apply gerko_limit (s.toSection.periodic_of_fixed hr.1)
    (s.toSection.regular_point s.no_earlier hr.1.1)
  apply s.toSection.limit_cycle s.no_earlier
    (s.toSection.tubes_of_projection s.no_earlier s.projection s.ray_cont s.through_zero) hr.1
  rcases (s.analytic r hr.1.1).eventually_eq_or_eventually_ne analyticAt_id with he|he
  · obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hr.2.1 _ isOpen_Ioo hr.1.1
    have hh := s.analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      isPreconnected_Ioo hr.1.1 he
    exact ((show P y < y from hy').ne (hh hy)).elim
  exact he

def ChainOfCycles (d : ℕ) (C : ℕ → ℕ → ℂ) (A : Set (Set ℂ)) : Prop :=
  (∀ U ∈ A, Changing d C U) ∧ A.Pairwise (fun U V => Nested U V ∨ Nested V U)

def sizes (d : ℕ) : Set ℕ :=
  {n | ∃ C A, ChainOfCycles d C A ∧ A.ncard = n}

def nestedNumber (d : ℕ) := sSup (sizes d)

theorem sizes_bound (hB : ∀ C, (realCycles d C).encard ≤ B) :
    ∀ n ∈ sizes d, n ≤ B := by
  rintro _ ⟨C,A,hA,rfl⟩
  have hm : MapsTo (fun U : Set ℂ => L '' U) A (realCycles d C) :=
    fun U h => (hA.1 U h).cycle
  have hf := finite_of_encard_le_coe (hB C)
  refine (ncard_le_ncard_of_injOn _ hm (image_injective.mpr (L).injective).injOn hf).trans ?_
  rw [← Nat.cast_le (α := ℕ∞),hf.cast_ncard_eq]
  exact hB C

theorem nested_le (hB : ∀ C, (realCycles d C).encard ≤ B) : nestedNumber d ≤ B := by
  have he : (sizes d).Nonempty := by
    exact ⟨0,0,∅,⟨by simp,by simp⟩,by simp⟩
  exact csSup_le he (sizes_bound hB)

theorem ChainOfCycles.le {A : Set (Set ℂ)} (hA : ChainOfCycles d C A)
    (hB : ∀ C, (realCycles d C).encard ≤ B) : A.ncard ≤ nestedNumber d :=
  le_csSup ⟨B,fun _ hn => sizes_bound hB _ hn⟩ (show A.ncard ∈ sizes d from ⟨C,A,hA,rfl⟩)

end Plane.Return.Predictor
