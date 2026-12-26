import Plane.ShearRaw
import Plane.ShearArcDefs
import Plane.MarkTangent

/-! # Invariance expressed by vanishing on each axis -/

noncomputable section
namespace Plane.Foliate.Route
open Euler.Net Filter Topology
open Resolve (Expansion Jet)
open Branch (jet jet_coeff jet_zero)

variable {F G : Pt → Pt} {A B : Jet} {ψ : ℝ → ℝ} {k : ℕ}

/-- Cancel a factor that is nonzero only on the punctured axis. -/
theorem cancel_axis {f g : ℝ → ℝ} (ha : AnalyticAt ℝ f 0)
    (he : ∀ᶠ x in 𝓝 (0:ℝ), f x = 0 → g x = 0)
    (hr : ∀ᶠ x in 𝓝[≠] (0:ℝ), g x = 0 → f x = 0) :
    (∀ᶠ x in 𝓝 (0:ℝ), f x = 0) ↔ ∀ᶠ x in 𝓝 (0:ℝ), g x = 0 := by
  refine ⟨fun h => (he.and h).mono fun _ hh => hh.1 hh.2,fun h => ?_⟩
  apply ha.eventually_eq_zero_or_eventually_ne_zero.resolve_right
  intro hn
  obtain ⟨x,hx,hne,hg⟩ := (hr.and (hn.and (h.filter_mono nhdsWithin_le_nhds))).exists
  exact hne (hx hg)

theorem flag_vertical (hf : Expansion A F) :
    Inv A false ↔ ∀ᶠ y in 𝓝 (0:ℝ), F ![0,y] 0 = 0 := by
  rw [← jet_zero (hf.axis_series 0).analyticAt,PowerSeries.ext_iff]
  apply forall_congr'
  intro i
  rw [jet_coeff,hf.axis_deriv,map_zero,mul_div_cancel_left₀ _ (by positivity)]
  rfl

theorem flag_horizontal (hf : Expansion A F) :
    Inv A true ↔ ∀ᶠ x in 𝓝 (0:ℝ), F ![x,0] 1 = 0 := by
  have ha : AnalyticAt ℝ (fun x => F ![x,0] 1) 0 :=
    by simpa [Chain.ray] using (Chain.ray_series hf 0 1).analyticAt
  rw [← jet_zero ha,PowerSeries.ext_iff]
  apply forall_congr'
  intro i
  have hd := Chain.ray_deriv hf 0 1 i
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))] at hd
  · simp [Chain.ray] at hd
    rw [jet_coeff,map_zero,hd,mul_div_cancel_left₀ _ (by positivity)]
    rfl
  intro j _ hj
  simp [zero_pow hj]

theorem flag_exceptional (hz : ψ 0 = 0) (hf : Expansion A F) (hg : Expansion B G)
    (he : ∀ᶠ z in 𝓝 (0:Pt), sheared F ψ z = z 1 ^ k • G z) :
    Inv B false ↔ Inv A false := by
  have ht : Tendsto (fun y : ℝ => (![0,y]:Pt)) (𝓝 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact tendsto_const_nhds
    exact tendsto_id
  have hh : ∀ᶠ y in 𝓝 (0:ℝ), F ![0,y] 0 = y^k * G ![0,y] 0 := by
    filter_upwards [ht.eventually he] with y hy
    simpa [sheared,shear,hz] using congrFun hy 0
  rw [flag_vertical hg,flag_vertical hf]
  apply cancel_axis (hg.axis_series 0).analyticAt
  · filter_upwards [hh] with y hy he using by rw [hy,he,mul_zero]
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with y hy hn he
  exact (mul_eq_zero.mp (hy.symm.trans he)).resolve_left (pow_ne_zero _ hn)

end Plane.Foliate.Route
