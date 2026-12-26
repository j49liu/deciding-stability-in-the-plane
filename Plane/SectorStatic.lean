import Plane.SectorTangent
import Plane.SectorSlide
import Plane.SectorRadius
import Plane.SectorOriginal

/-! # Testing a boundary departure without following a trajectory -/
noncomputable section
namespace Plane.Sector
open Set Filter Topology Metric

variable {X B : ℂ → ℂ} {b d : Evolution ℂ} {z : ℂ} {R r : ℝ}

theorem tangent_radial (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hn : ¬ X =ᶠ[𝓝 0] 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → X z = 0 → ∀ B : ℂ → ℂ, Tangent X B z →
      B z ≠ 0 → inner ℝ z (B z) ≠ 0 := by
  apply zero_transfer ha hz hn
  intro γ hγ h₀ hn' _
  filter_upwards [hγ.eventually_analyticAt,regular_near hγ h₀ hn',
    branch_radial hγ h₀ hn'] with s hs hv hr hs' hl B ht hb
  obtain ⟨q,H,_,hH,_,hq,he,hf⟩ := branch_coordinates hs (hv hs')
  apply contact_radial _ hb (hr hs')
  rw [contact,← hf]
  apply ht H hH
  filter_upwards [he,hl _ hq] with y he' h₂ hy
  obtain ⟨t,ht',rfl⟩ := h₂ hy
  exact he'.mpr (congrArg γ (show q (γ t) = t from ht').symm)

def Sliding (X B : ℂ → ℂ) (S : Set ℂ) : Set ℂ :=
  {z | z ∈ frontier S ∧ Tangent X B z ∧ inner ℝ z (B z) < 0}

variable {ι : Type} [Fintype ι] [Nonempty ι] (P : Fan ι r)

theorem Fan.sliding (hp : P.Equilibria X) (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0)
    (hn : ¬ X =ᶠ[𝓝 0] 0) (hr : 0 < r) (hb : b.Solves B) (hd : d.Solves (-B))
    (hB : AnalyticAt ℝ B 0) (hi : ∀ z, z ≠ 0 → ‖z‖ < r → B z ≠ 0)
    (hw : b.ForwardComplete) (hv : b.Reverses d) (i : P.Cut) :
    ∃ δ > 0, ∀ x ∈ Sliding X B (P.region i), x ≠ 0 → ‖x‖ < δ →
      b.Attracted x ∧ ∀ t, 0 ≤ t → b.run x t ∈ closure (P.region i) := by
  obtain ⟨a,ha',h⟩ := Metric.eventually_nhds_iff.mp
    ((contacts ha hz hn hb hd hB).and ((tangent_radial ha hz hn).and hB.eventually_analyticAt))
  let K := Sliding X B (P.region i)
  let δ := min a r
  have hc (z : ℂ) (hl : ‖z‖ < δ) := h (y := z) (by simpa using (lt_min_iff.mp hl).1)
  have hf (z : ℂ) (hl : ‖z‖ < δ) : ContinuousAt (fun y => inner ℝ y (B y)) z :=
    continuousAt_id.inner (hc z hl).2.2.continuousAt
  have hk (z : ℂ) (hcl : z ∈ closure K) (hne : z ≠ 0) (hl : ‖z‖ < δ) : z ∈ K := by
    have h₁ : z ∈ frontier (P.region i) :=
      closure_minimal (s := K) (fun _ h => h.1) isClosed_frontier hcl
    have h₂ := Tangent.limit (X := X) (hc z hl).2.2.continuousAt hcl (fun _ h => h.2.1)
    have h₃ : inner ℝ z (B z) ≤ 0 := by
      by_contra! he
      obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually
        ((hf z hl).tendsto.eventually (lt_mem_nhds he))).exists
      exact (not_lt_of_ge hy'.le) hy.2.2
    have h₄ := (lt_min_iff.mp hl).2
    exact ⟨h₁,h₂,h₃.lt_of_ne ((hc z hl).2.1 hne
      (P.frontier_zero hp i ⟨norm_pos_iff.mpr hne,h₄⟩ h₁) B h₂ (hi _ hne h₄))⟩
  have hstay (z : ℂ) (h₁ : z ∈ K) (hne : z ≠ 0) (hl : ‖z‖ < δ) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), b.run z t ∈ K := by
    have he := P.frontier_local hp i hne (lt_min_iff.mp hl).2 h₁.1
    have hx := he.self_of_nhds.mpr h₁.1
    have ht : Tendsto (b.run z) (𝓝 0) (𝓝 z) := by
      simpa only [b.start] using (hb z 0 le_rfl (b.initial z)).continuousAt.tendsto
    have hp' := h₁.2.1.preserved ((hc z hl).1 hne hx)
    have ho := ht.eventually (he.and (hp'.and ((hf z hl).tendsto.eventually
      (gt_mem_nhds h₁.2.2))))
    filter_upwards [ho.filter_mono nhdsWithin_le_nhds,(hp'.self_of_nhds hx).1]
      with t h h'
    exact ⟨h.1.mp h',((h.2.1 h').1.tangent hb h'),h.2.2⟩
  refine ⟨δ,lt_min ha' hr,fun x hx hx' hl => ?_⟩
  obtain ⟨ht,ht'⟩ := slide_local hw hb hv hk hstay (fun _ h _ _ => h.2.2) hx hx' hl
  exact ⟨ht,fun t h => (ht' t h).1.1.1⟩

end Plane.Sector
