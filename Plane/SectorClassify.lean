import Plane.SectorSupport
import Plane.SectorLocal

/-! # Invariance or transversality on every punctured equilibrium arm -/
noncomputable section
namespace Plane.Sector
open Set Filter Topology Metric

variable {X B : ℂ → ℂ} {b d : Evolution ℂ} {γ : ℝ → ℂ} {s : ℝ}

def Preserved (X : ℂ → ℂ) (b : Evolution ℂ) (y : ℂ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), X (b.run y t) = 0

theorem tangent_preserved (hb : b.Solves B) (ha : AnalyticAt ℝ γ s)
    (hB : AnalyticAt ℝ B (γ s)) (hv : deriv γ s ≠ 0)
    (h : ∀ᶠ u in 𝓝 s, contact γ B u = 0)
    (hx : ∀ᶠ t in 𝓝 s, X (γ t) = 0) : Preserved X b (γ s) := by
  obtain ⟨q,hq,hc,hd⟩ := tangent_solution ha hB hv h
  have hh := match_run hb hB (y := γ ∘ q) (congrArg γ hq) hd
  have ht : Tendsto q (𝓝 0) (𝓝 s) := hq ▸ hc.tendsto
  filter_upwards [hh.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
    (ht.eventually hx).filter_mono nhdsWithin_le_nhds] with t hh' ht'
  rw [hh'.2]
  exact ht'

def ContactAt (X : ℂ → ℂ) (b d : Evolution ℂ) (B : ℂ → ℂ) (z : ℂ) :=
  (∀ᶠ y in 𝓝 z, X y = 0 → Preserved X b y ∧ Preserved X d y) ∨
  ∃ (H : ℂ → ℝ) (v : ℂ), v ≠ 0 ∧ AnalyticAt ℝ H z ∧ fderiv ℝ H z = normalCLM v ∧
    (∀ᶠ y in 𝓝 z, H y = 0 ↔ X y = 0) ∧ normalCLM v (B z) ≠ 0

theorem regular_near (ha : AnalyticAt ℝ γ 0) (hz : γ 0 = 0)
    (hn : ¬ γ =ᶠ[𝓝 0] 0) : ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 → deriv γ s ≠ 0 := by
  rcases ha.deriv.eventually_eq_or_eventually_ne (analyticAt_const (v := (0:ℂ))) with h|h
  · obtain ⟨t,ht,ht'⟩ := ((branch_regular ha hz hn).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
    exact (ht ht').elim
  exact eventually_nhdsWithin_iff.mp h

theorem contacts (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hn : ¬ X =ᶠ[𝓝 0] 0)
    (hb : b.Solves B) (hd : d.Solves (-B)) (hB : AnalyticAt ℝ B 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → X z = 0 → ContactAt X b d B z := by
  apply zero_transfer ha hz hn
  intro γ hγ h₀ hn' hX
  have ht : Tendsto γ (𝓝 0) (𝓝 0) := h₀ ▸ hγ.continuousAt.tendsto
  have hreg := regular_near hγ h₀ hn'
  rcases (contact_analytic hγ h₀ hB).eventually_eq_or_eventually_ne
    (analyticAt_const (v := (0:ℝ))) with h|h
  · have hv : ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 → Preserved X b (γ s) ∧ Preserved X d (γ s) := by
      filter_upwards [hγ.eventually_analyticAt,ht.eventually hB.eventually_analyticAt,hreg,
        h.eventually_nhds,hX.eventually_nhds] with s hγ' hB' hs hh hx hs'
      refine ⟨tangent_preserved hb hγ' hB' (hs hs') hh hx,
        tangent_preserved hd hγ' hB'.neg (hs hs') ?_ hx⟩
      filter_upwards [hh] with t he
      rw [contact,Pi.neg_apply,map_neg,show normalCLM _ _ = 0 from he,neg_zero]
    filter_upwards [hv.eventually_nhds] with s hs hs₀ hl
    left
    let U := {t | Preserved X b (γ t) ∧ Preserved X d (γ t)}
    have hu : U ∈ 𝓝 s := by
      filter_upwards [hs,eventually_ne_nhds hs₀] with t h h' using h h'
    filter_upwards [hl U hu] with y hy he
    obtain ⟨t,ht',rfl⟩ := hy he
    exact ht'
  filter_upwards [hγ.eventually_analyticAt,hreg,eventually_nhdsWithin_iff.mp h,
    hX.eventually_nhds] with s hγ' hs hh hx hs₀ hl
  obtain ⟨q,H,hq,hH,hq₀,hq',he,hf⟩ := branch_coordinates hγ' (hs hs₀)
  refine .inr ⟨H,deriv γ s,hs hs₀,hH,hf,?_,hh hs₀⟩
  have hu : Tendsto q (𝓝 (γ s)) (𝓝 s) := by simpa only [hq₀] using hq.continuousAt.tendsto
  filter_upwards [he,hu.eventually hx,hl _ hq'] with y he' h₁ h₂
  constructor
  · intro hy
    exact (congrArg X (he'.mp hy)).trans h₁
  · intro hy
    obtain ⟨t,ht',rfl⟩ := h₂ hy
    exact he'.mpr (congrArg γ (show q (γ t) = t from ht').symm)

variable {ι : Type} [Fintype ι] [Nonempty ι] {r : ℝ} (P : Fan ι r)

private theorem preserved_frontier {z : ℂ} {S : Set ℂ} (hb : b.Solves B)
    (he : ∀ᶠ y in 𝓝 z, X y = 0 ↔ y ∈ frontier S) (hp : Preserved X b z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), b.run z t ∈ frontier S := by
  have ht : Tendsto (b.run z) (𝓝 0) (𝓝 z) := by
    simpa only [b.start] using (hb z 0 le_rfl (b.initial z)).continuousAt.tendsto
  filter_upwards [hp,(ht.eventually he).filter_mono nhdsWithin_le_nhds] with t h₁ h₂
  exact h₂.mp h₁

theorem Fan.classified (hp : P.Equilibria X) (ha : AnalyticAt ℝ X 0)
    (hz : X 0 = 0) (hn : ¬ X =ᶠ[𝓝 0] 0) (hr : 0 < r)
    (hb : b.Solves B) (hd : d.Solves (-B)) (hB : AnalyticAt ℝ B 0) :
    ∃ δ > 0, ∀ i, Classified b d B (P.region i) δ := by
  obtain ⟨a,ha',hh⟩ := Metric.eventually_nhds_iff.mp (contacts ha hz hn hb hd hB)
  refine ⟨min a r,lt_min ha' hr,?_⟩
  intro i z hf hn' hl
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hl
  have hu := P.frontier_local hp i hn' h₂ hf
  have hx := hu.self_of_nhds.mpr hf
  rcases hh (y := z) (by simpa using h₁) hn' hx with h|⟨H,v,hv,hH,hH',he,ht⟩
  · left
    filter_upwards [hu.eventually_nhds,h] with y he hh' hy
    obtain ⟨h₁,h₂⟩ := hh' (he.self_of_nhds.mpr hy)
    exact ⟨preserved_frontier hb he h₁,preserved_frontier hd he h₂⟩
  exact .inr (Fan.transverse hp hH hH' hv ⟨norm_pos_iff.mpr hn',h₂⟩ he hx ht i)

end Plane.Sector
