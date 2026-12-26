import Plane.RevisionNumber
import Plane.ShearPolynomialTests

/-! # The polynomial table predictor with a bound by sign-changing cycles -/
noncomputable section
namespace Plane.Return.Predictor
open Set Filter Topology Evolution.PolynomialChart LocalFlow ChooseRay
variable {d B : ℕ} {C : ℕ → ℕ → ℂ} {P : ℝ → ℝ} {a : ℝ}

def TransverseRay (S : AnalyticSection (original d C) P a) :=
  S.ray = Slit.pt 1 ∧ ∀ r ∈ Ioo 0 a, (raw d C (S.ray r)).im ≠ 0

def OrderedCycles (d : ℕ) :=
  ∀ {C : ℕ → ℕ → ℂ} {P : ℝ → ℝ} {a : ℝ} (S : AnalyticSection (original d C) P a),
    TransverseRay S → ∀ {r s : ℝ}, r ∈ Fixed P a → s ∈ Fixed P a → r < s →
      Nested (orbit (original d C) (S.ray r)) (orbit (original d C) (S.ray s))

theorem TransverseRay.count {S : AnalyticSection (original d C) P a} (h : TransverseRay S)
    (ho : OrderedCycles d) (hB : ∀ C, (realCycles d C).encard ≤ B) :
    (Crossing P a).ncard ≤ nestedNumber d := by
  let O (r : ℝ) := orbit (original d C) (S.ray r)
  have hi : InjOn O (Crossing P a) := fun _ hr _ hs he =>
    S.toSection.cycle_injective S.no_earlier hr.1 hs.1 he
  have hn : ChainOfCycles d C (O '' Crossing P a) := by
    constructor
    · rintro _ ⟨r,hr,rfl⟩
      exact ⟨P,a,S,r,h.1,h.2 r hr.1.1,hr,rfl⟩
    rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩ he
    rcases lt_or_gt_of_ne (ne_of_apply_ne O he) with hlt|hlt
    · exact .inl (ho S h hr.1 hs.1 hlt)
    exact .inr (ho S h hs.1 hr.1 hlt)
  rw [← hi.ncard_image]
  exact hn.le hB

theorem returned {s : Bool}
    (R : Slit.Ray (turn s (original d C)) (ChooseRay.field s (raw d C)) 1 P a)
    (hd : (turn s (original d C)).Solves (ChooseRay.field s (raw d C)))
    (ha : AnalyticOnNhd ℝ P (Ioo 0 a)) :
    TransverseRay (R.analyticSection hd ha).unturn := by
  have he : (R.analyticSection hd ha).unturn.ray = Slit.pt 1 := by
    funext r
    change mirror s (R.ray r) = Slit.pt 1 r
    simp [R.shape,Slit.pt]
  refine ⟨he,fun r hr => ?_⟩
  rw [he]
  have hh := (R.hits _ hr).depart
  simp only [Cycle.speed,Slit.pt,mul_one,map_one,ChooseRay.field,mirror_real,mirror_im] at hh
  simp only [Slit.pt,mul_one]
  intro hz
  simp [hz,orient] at hh

end Plane.Return.Predictor
