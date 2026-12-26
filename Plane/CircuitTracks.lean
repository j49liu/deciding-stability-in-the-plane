import Plane.CircuitJoin

/-! # Labels constant on curves tangent to the field -/
noncomputable section
namespace Plane.Foliate.Circuit
open Euler.Net AlgebraicSeries Resolve Filter Topology BlowupLift Set

def Tangent (V : ℂ → ℂ) (z : ℝ → ℂ) (t : ℝ) :=
  ∃ r : ℝ, HasDerivAt z (r • V (z t)) t

/-- An arbitrary first integral on a sector. It need only be defined
on its interior, and may take unrelated values on opposite sides. -/
def Tracks (V : ℂ → ℂ) (P : ℂ → Prop) (L : ℂ → ℝ) :=
  ∃ U ∈ 𝓝 (0:ℂ), ∀ z : ℝ → ℂ,
    (∀ t ∈ Icc (0:ℝ) 1, z t ∈ U ∧ P (z t) ∧ Tangent V z t) → L (z 0) = L (z 1)

variable {F G : Pt → Pt} {A : Jet} {b s i j u : Bool} {P Q : ℂ → Prop}
  {c : ℝ} {m : ℕ} {L : ℂ → ℝ}

theorem Tracks.step (h : Tracks (complexify F) P L) (hs : Step A F s c m G)
    (u : Bool) (hp : ∀ᶠ w in 𝓝 (0:ℂ), Q w → projected s c u P w) :
    Tracks (complexify G) Q (pull L s c) := by
  let p := Chart.mk s c
  obtain ⟨U,hu,h⟩ := h
  have ht : Tendsto p.project (𝓝 0) (𝓝 0) := by
    simpa using (p.analytic_project 0).continuousAt.tendsto
  refine ⟨_,((ht.eventually (eventually_mem_set.mpr hu)).and (hp.and hs.divided)),?_⟩
  intro z hz
  apply h (p.project ∘ z)
  intro t he
  obtain ⟨⟨ha,hb,hc⟩,hd,r,hr⟩ := hz t he
  have hn := right_ne_zero_of_mul (hb hd).1.ne'
  refine ⟨ha,(hb hd).2,r / (z t).re^m * p.det (z t),Chart.project_deriv ?_⟩
  change p.adj (complexify F) (z t) = (z t).re ^ m • complexify G (z t) at hc
  rw [hc,← mul_smul,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact hr

theorem Tracks.incident (h : Tracks (complexify F) (region b i j) L)
    (hs : Step A F s c m G) (hc : s = true → c = 0) (hu : compatible b i j s c u) :
    Tracks (complexify G) (region (old b s c) u (retained i j s u)) (pull L s c) :=
  h.step hs u ((projected_region hc).mono fun _ he h' => he.mpr ⟨hu,h'⟩)

end Plane.Foliate.Circuit
