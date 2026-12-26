import Plane.ArmCompile

/-! # Correctness of the sign query for a chosen slope -/
noncomputable section
namespace Plane.Chain.Arm
open Euler.Net Filter Topology
open Escape (coords)
variable {X : ℂ → ℂ} {v : ℕ → Pt → ℝ} {e : ℕ}

theorem code_test (hv : System e v)
    (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, pointField X z k = value (fun i => v i z) (field e k))
    (ha : AnalyticAt ℝ X 0) (s m : ℕ) :
    ∀ᶠ z in 𝓝 (0:ℂ), (code (pad e) s m).test (padded v) (coords z) ↔
      Sector.JetTest X (slope s) m z := by
  have hh : ∀ᶠ z in 𝓝 (0:ℂ), ∀ n < m,
      All (fun i => padded v i (coords z)) (clause (jetTerm (pad e) s) (matrixTerm (pad e) s) n) ↔
        Sector.First X (slope s) n z ∧ Sector.RadialTest X (slope s) n z := by
    apply (eventually_all_finite (Set.finite_Iio m)).mpr
    intro n _
    have hj : ∀ᶠ z in 𝓝 (0:ℂ), ∀ j ≤ n+1, ∀ k,
        eval (padded v) (jetTerm (pad e) s j k) (coords z) =
        coords (Sector.diff X (slope s) j z) k :=
      (eventually_all_finite (Set.finite_Iic _)).mpr
        fun j _ => jetTerm_correct hv.pad (padded_field he) ha s j
    filter_upwards [hj,matrixTerm_correct hv.pad (padded_field he) ha s n] with z h₁ h₂
    exact clause_iff rfl rfl h₁ h₂
  filter_upwards [hh] with z h
  constructor
  · rintro ⟨C,hC,h'⟩
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hC
    exact ⟨n,List.mem_range.mp hn,(h _ (List.mem_range.mp hn)).mp h'⟩
  rintro ⟨n,hn,h'⟩
  exact ⟨_,List.mem_map_of_mem (List.mem_range.mpr hn),(h n hn).mpr h'⟩

theorem point_zero : pointField X =ᶠ[𝓝 0] 0 ↔ X =ᶠ[𝓝 0] 0 := by
  have ht : Tendsto coords (𝓝 0) (𝓝 0) := by simpa using coords.continuousAt.tendsto (x := 0)
  have hu : Tendsto coords.symm (𝓝 0) (𝓝 0) := by
    simpa using coords.symm.continuousAt.tendsto (x := 0)
  constructor
  · intro h
    filter_upwards [ht.eventually h] with z hz
    exact coords.map_eq_zero_iff.mp ((pointField_coords X z).symm.trans hz)
  intro h
  filter_upwards [hu.eventually h] with z hz
  simp [pointField,show X (coords.symm z) = 0 from hz]

theorem code_iff (hv : System e v)
    (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, pointField X z k = value (fun i => v i z) (field e k))
    (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hn : ¬ X =ᶠ[𝓝 0] 0) {s m : ℕ}
    (hm : Sector.diff X (slope s) m 0 ≠ 0) :
    (code (pad e) s m).accumulates (padded v) (pointField X) ↔ Sector.ArmTest X := by
  rw [Sector.jet_iff ha hz hn hm]
  have ht : Tendsto coords (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa using (coords.continuousAt (x := 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with z hz using mt coords.map_eq_zero_iff.mp hz
  have hu : Tendsto coords.symm (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa using (coords.symm.continuousAt (x := 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with z hz using mt coords.symm.map_eq_zero_iff.mp hz
  have hh := (code_test hv he ha s m).filter_mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  constructor
  · intro h
    apply hu.frequently (p := fun z => X z = 0 ∧ Sector.JetTest X (slope s) m z)
    apply (h.and_eventually (hu.eventually hh)).mono
    rintro y ⟨⟨hy,hy'⟩,hh'⟩
    rw [coords.apply_symm_apply] at hh'
    exact ⟨coords.map_eq_zero_iff.mp hy,hh'.mp hy'⟩
  intro h
  apply ht.frequently (p := fun y => pointField X y = 0 ∧ (code (pad e) s m).test (padded v) y)
  apply (h.and_eventually hh).mono
  rintro z ⟨⟨hz,hz'⟩,hh'⟩
  exact ⟨by rw [pointField_coords,hz,map_zero],hh'.mpr hz'⟩

end Plane.Chain.Arm
