import Plane.ArmTransverse
import Plane.SectorLimitTest

/-!
# Testing tangency using the next-to-leading derivative

If the first nonzero transverse derivative of the field is of order n+1,
its derivative of order n is a pair of equations of the curve. Their
joint derivative has rank one. The kernel determines its tangent line.
-/
noncomputable section
namespace Plane.Sector
open Filter Topology Complex
open scoped ComplexConjugate

variable {X : ℂ → ℂ} {z w v u : ℂ} {γ : ℝ → ℂ} {s : ℝ} {n : ℕ}

private theorem decompose (u v : ℂ) :
    normSq u • v = alongCLM u v • u + normalCLM u v • (I * u) := by
  change normSq u • v = (conj u * v).re • u + (conj u * v).im • (I * u)
  simp only [real_smul, ← mul_assoc, ← add_mul,re_add_im]
  rw [← mul_conj]
  ring

theorem normal_ne {A : ℂ →L[ℝ] ℂ} (hu : u ≠ 0) (ha : A u = 0) (hv : A v ≠ 0) :
    normalCLM u v ≠ 0 := by
  intro he
  have hh := congrArg A (decompose u v)
  rw [map_smul,map_add,map_smul,ha,smul_zero,he,zero_smul,map_zero,add_zero] at hh
  exact smul_ne_zero (normSq_pos.mpr hu).ne' hv hh

theorem kernel {A : ℂ →L[ℝ] ℂ} (hu : u ≠ 0) (ha : A u = 0) (hv : A v ≠ 0)
    (hw : A w = 0) : ∃ a : ℝ, w = a • u := by
  have hh (x : ℂ) : normSq u • A x = normalCLM u x • A (I * u) := by
    have h := congrArg A (decompose u x)
    rwa [map_smul,map_add,map_smul,ha,smul_zero,zero_add,map_smul] at h
  have hn : A (I * u) ≠ 0 := by
    intro he
    exact smul_ne_zero (normSq_pos.mpr hu).ne' hv ((hh v).trans (by rw [he,smul_zero]))
  have he := hh w
  rw [hw,smul_zero] at he
  have hz := (smul_eq_zero.mp he.symm).resolve_right hn
  refine ⟨(normSq u)⁻¹ * alongCLM u w,?_⟩
  rw [mul_smul,← add_zero (alongCLM u w • u),← show normalCLM u w • (I * u) = 0 by
    rw [hz,zero_smul],← decompose,inv_smul_smul₀ (normSq_pos.mpr hu).ne']

theorem along_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℂ → E} (ha : AnalyticAt ℝ H (γ s)) (hg : AnalyticAt ℝ γ s)
    (he : ∀ᶠ t in 𝓝 s, H (γ t) = 0) :
    fderiv ℝ H (γ s) (deriv γ s) = 0 := by
  have hd := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt s hg.differentiableAt.hasDerivAt
  exact hd.unique ((hasDerivAt_const s (0:E)).congr_of_eventuallyEq he)

theorem tangent_matrix (ha : AnalyticAt ℝ X (γ s)) (hg : AnalyticAt ℝ γ s)
    (hv : deriv γ s ≠ 0) (hx : ∀ᶠ t in 𝓝 s, X (γ t) = 0)
    (he : ∀ᶠ z in 𝓝 (γ s), X z = 0 → diff X v n z = 0)
    (hn : diff X v (n+1) (γ s) ≠ 0) :
    Tangent X (diff X v (n+1)) (γ s) ↔
      fderiv ℝ (diff X v n) (γ s) (diff X v (n+1) (γ s)) = 0 := by
  have hd := diff_analytic ha v n
  constructor
  · intro ht
    have aux (L : ℂ →L[ℝ] ℝ) : L (fderiv ℝ (diff X v n) (γ s) (diff X v (n+1) (γ s))) = 0 := by
      have h := ht (L ∘ diff X v n) ((L.analyticAt _).comp hd)
        (he.mono fun _ h hz => by simp [h hz])
      rw [(L.hasFDerivAt.comp _ hd.differentiableAt.hasFDerivAt).fderiv] at h
      exact h
    exact Complex.ext (aux reCLM) (aux imCLM)
  intro h H hH he'
  have h₁ := along_deriv hd hg (((hg.continuousAt.tendsto.eventually he).and hx).mono
    fun _ h => h.1 h.2)
  rw [diff_succ ha] at hn
  obtain ⟨a,hu⟩ := kernel hv h₁ hn h
  rw [hu,map_smul,along_deriv hH hg (((hg.continuousAt.tendsto.eventually he').and hx).mono
    fun _ h => h.1 h.2),smul_zero]

end Plane.Sector
