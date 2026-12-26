import Plane.SectorClassify

/-!
# Tangency on the punctured zero set

At a regular point of the underlying curve this condition tests the
annihilator of its tangent line. It uses all local equations, so the
condition also works when the supplied equation has a multiple zero.
-/
noncomputable section
namespace Plane.Sector
open Set Filter Topology Metric

def Tangent (X B : ℂ → ℂ) (z : ℂ) :=
  ∀ H : ℂ → ℝ, AnalyticAt ℝ H z →
    (∀ᶠ y in 𝓝 z, X y = 0 → H y = 0) → fderiv ℝ H z (B z) = 0

variable {X B : ℂ → ℂ} {b d : Evolution ℂ} {z : ℂ} {S : Set ℂ}

theorem Preserved.tangent (h : Preserved X b z) (hb : b.Solves B) (hz : X z = 0) :
    Tangent X B z := by
  intro H hH he
  have hd := hb z 0 le_rfl (b.initial z)
  have ht : Tendsto (b.run z) (𝓝 0) (𝓝 z) := by
    simpa only [b.start] using hd.continuousAt.tendsto
  have h₁ : DifferentiableAt ℝ H (b.run z 0) := by rw [b.start]; exact hH.differentiableAt
  have hv := h₁.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [b.start] at hv
  have he' : H ∘ b.run z =ᶠ[𝓝[≥] (0:ℝ)] fun _ => (0:ℝ) := by
    filter_upwards [self_mem_nhdsWithin,(ht.eventually he).filter_mono nhdsWithin_le_nhds,
      (eventually_nhdsWithin_iff.mp h).filter_mono nhdsWithin_le_nhds] with t ht' hh hh'
    apply hh
    rcases (mem_Ici.mp ht').eq_or_lt with ht'|ht'
    · rw [← ht',b.start,hz]
    exact hh' ht'
  have hc := (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
    he' (by simp [b.start,he.self_of_nhds hz])
  exact (hv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hc.derivWithin (uniqueDiffWithinAt_Ici _))

theorem Tangent.limit (hc : ContinuousAt B z) (h : z ∈ closure S)
    (hs : ∀ y ∈ S, Tangent X B y) : Tangent X B z := by
  intro H hH he
  have hu : ContinuousAt (fun y => fderiv ℝ H y (B y)) z :=
    hH.fderiv.continuousAt.clm_apply hc
  by_contra hn
  obtain ⟨y,hy,hh,he',hne⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    (hH.eventually_analyticAt.and (he.eventually_nhds.and (hu.eventually_ne hn)))).exists
  exact hne (hs y hy H hh he')

theorem Tangent.neg (h : Tangent X B z) : Tangent X (-B) z := by
  intro H ha he
  rw [Pi.neg_apply,map_neg,h H ha he,neg_zero]

theorem Tangent.preserved (h : Tangent X B z) (hc : ContactAt X b d B z) :
    ∀ᶠ y in 𝓝 z, X y = 0 → Preserved X b y ∧ Preserved X d y := by
  rcases hc with h'|⟨H,v,_,ha,hd,he,hn⟩
  · exact h'
  have hh := h H ha (he.mono fun _ h => h.mpr)
  rw [hd] at hh
  exact (hn hh).elim

end Plane.Sector
