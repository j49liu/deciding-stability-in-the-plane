import Plane.ArmPoint

/-!
# A finite system of sign tests for the extra boundary condition

One transverse direction suffices for the entire punctured zero set.
Its derivative bound is obtained by looking at the origin only.
-/
noncomputable section
namespace Plane.Sector
open Filter Topology

variable {X : ℂ → ℂ} {v : ℂ} {m : ℕ}

theorem jet_test (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hn : ¬ X =ᶠ[𝓝 0] 0)
    (hm : diff X v m 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → X z = 0 → (Active X z ↔ JetTest X v m z) := by
  apply zero_transfer ha hz hn
  intro γ hγ h₀ hne hx
  obtain ⟨n,hl,hf⟩ := first_along ha hγ h₀ hx hm
  have ht : Tendsto γ (𝓝 0) (𝓝 0) := h₀ ▸ hγ.continuousAt.tendsto
  have hp : ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 → γ s ≠ 0 := by
    rcases hγ.eventually_eq_or_eventually_ne (analyticAt_const (v := (0:ℂ))) with h|h
    · exact (hne h).elim
    exact eventually_nhdsWithin_iff.mp h
  filter_upwards [hγ.eventually_analyticAt,ht.eventually ha.eventually_analyticAt,
    regular_near hγ h₀ hne,hx.eventually_nhds,hf.eventually_nhds,hp,
    ht.eventually (tangent_radial ha hz hn)] with s hγ' ha' hd he hh hp' hr hs hloc
  have hu : ∀ᶠ t in 𝓝 s, First X v n (γ t) := by
    filter_upwards [hh,eventually_ne_nhds hs] with t h h' using h h'
  rw [hu.self_of_nhds.test hl]
  apply point_test ha' hγ' (hd hs) he hu _ (hr (hp' hs) he.self_of_nhds)
  filter_upwards [hloc _ hu] with y hy hy'
  obtain ⟨t,ht',rfl⟩ := hy hy'
  exact (show First X v n (γ t) from ht').1 _ le_rfl

def Accumulates (X : ℂ → ℂ) (v : ℂ) (m : ℕ) :=
  ∃ᶠ z in 𝓝[≠] (0:ℂ), X z = 0 ∧ JetTest X v m z

theorem jet_iff (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hn : ¬ X =ᶠ[𝓝 0] 0)
    (hm : diff X v m 0 ≠ 0) : ArmTest X ↔ Accumulates X v m := by
  apply frequently_congr
  filter_upwards [self_mem_nhdsWithin,(jet_test ha hz hn hm).filter_mono
    nhdsWithin_le_nhds] with z hz' hh
  exact ⟨fun h => ⟨h.1,(hh hz' h.1).mp h⟩,fun h => (hh hz' h.1).mpr h.2⟩

end Plane.Sector
