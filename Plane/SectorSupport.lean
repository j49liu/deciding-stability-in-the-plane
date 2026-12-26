import Plane.SectorContact
import Plane.SectorFrontier
import Plane.SectorBoundary

/-! # A smooth arc separating two regions supports each local side -/
noncomputable section
namespace Plane.Sector
open Complex Filter Topology Set Metric
open scoped ComplexConjugate

variable {H : ℂ → ℝ} {z v : ℂ}

theorem chart (h : AnalyticAt ℝ H z) (hd : fderiv ℝ H z = normalCLM v)
    (hv : v ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ), z ∈ e.source ∧ ∀ y, (e y).2 = H y := by
  let T := fun y => (alongCLM v y,H y)
  let A := (alongCLM v).prod (normalCLM v)
  have hn : conj v ≠ 0 := by simpa using hv
  let L := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr (show Function.Injective A from fun x y h =>
      mul_left_cancel₀ hn (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))))
    (LinearMap.range_eq_top.mpr (show Function.Surjective A from fun p => by
      let w : ℂ := ⟨p.1,p.2⟩
      refine ⟨w / conj v,Prod.ext ?_ ?_⟩
      · change (conj v * (w / conj v)).re = p.1
        rw [mul_div_cancel₀ _ hn]
      · change (conj v * (w / conj v)).im = p.2
        rw [mul_div_cancel₀ _ hn]))
  have ht : HasStrictFDerivAt T L.toContinuousLinearMap z := by
    change HasStrictFDerivAt T ((alongCLM v).prod (normalCLM v)) z
    rw [← hd]
    exact (alongCLM v).hasStrictFDerivAt.prodMk h.hasStrictFDerivAt
  exact ⟨ht.toOpenPartialHomeomorph T,ht.mem_toOpenPartialHomeomorph_source,fun _ => rfl⟩

variable {ι : Type} {r : ℝ} [Fintype ι] [Nonempty ι] {X : ℂ → ℂ}
    {P : Fan ι r} {i j : P.Cut}

theorem Fan.one_region (hp : P.Equilibria X) {U : Set ℂ} (hu : IsPreconnected U)
    (hm : ∀ y ∈ U, ‖y‖ ∈ Ioo 0 r ∧ X y ≠ 0) (hi : (U ∩ P.region i).Nonempty) :
    U ⊆ P.region i := by
  apply hu.subset_of_closure_inter_subset (P.region_open i) hi
  rintro y ⟨hc,hy⟩
  obtain ⟨j,hj⟩ := (P.moving hp y).mpr (hm _ hy)
  by_cases he : i = j
  · exact he.symm ▸ hj
  obtain ⟨w,hw,hv⟩ := mem_closure_iff.mp hc _ (P.region_open j) hj
  exact False.elim (disjoint_left.mp (P.disjoint he) hv hw)

private theorem Fan.opposite (hp : P.Equilibria X) (hij : i ≠ j)
    (h : AnalyticAt ℝ H z) (hd : fderiv ℝ H z = normalCLM v) (hv : v ≠ 0)
    (hz : ‖z‖ ∈ Ioo 0 r) (he : ∀ᶠ y in 𝓝 z, H y = 0 ↔ X y = 0)
    (hj : z ∈ closure (P.region j)) :
    (∀ᶠ y in 𝓝 z, y ∈ closure (P.region i) → 0 ≤ H y) ∨
    (∀ᶠ y in 𝓝 z, y ∈ closure (P.region i) → H y ≤ 0) := by
  obtain ⟨e,hs,he'⟩ := chart h hd hv
  have ht := e.map_source hs
  have hm := (continuous_norm.tendsto z).eventually (isOpen_Ioo.eventually_mem hz)
  have hh : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
    simpa only [e.left_inv hs] using (e.symm.continuousAt ht).tendsto
  obtain ⟨δ,hδ,ha⟩ := Metric.eventually_nhds_iff.mp
    ((e.open_target.eventually_mem ht).and (hh.eventually (he.and hm)))
  let V := ball (e z) δ
  let U := {y | y ∈ e.source ∧ e y ∈ V}
  have ho : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hu : z ∈ U := ⟨hs,mem_ball_self hδ⟩
  obtain ⟨w,hw,hwj⟩ := mem_closure_iff.mp hj U ho hu
  have avoid (I : Set ℝ) (hc : Convex ℝ I) (hi : 0 ∉ I) (hw' : H w ∈ I) :
      ∀ᶠ y in 𝓝 z, y ∈ closure (P.region i) → H y ∉ I := by
    let A := V ∩ (univ ×ˢ I)
    have hA : Convex ℝ A := (convex_ball ..).inter (convex_univ.prod hc)
    have hsub : A ⊆ e.target := fun _ hx => (ha hx.1).1
    have hc' := hA.isPreconnected.image _ (e.symm.continuousOn.mono hsub)
    have hm' (y : ℂ) (hy : y ∈ e.symm '' A) : ‖y‖ ∈ Ioo 0 r ∧ X y ≠ 0 := by
      obtain ⟨x,hx,rfl⟩ := hy
      obtain ⟨ht',he₀,hx'⟩ := ha hx.1
      refine ⟨hx',fun h₀ => hi ?_⟩
      have h₁ := he₀.mpr h₀
      rw [← he',e.right_inv ht'] at h₁
      exact h₁ ▸ hx.2.2
    have hmem (y : ℂ) (hy : y ∈ U) (hhy : H y ∈ I) : y ∈ e.symm '' A :=
      ⟨e y,⟨hy.2,mem_univ _,by rw [he']; exact hhy⟩,e.left_inv hy.1⟩
    have hr' := Fan.one_region hp hc' hm' ⟨w,hmem w hw hw',hwj⟩
    filter_upwards [ho.mem_nhds hu] with y hy hy' he₀
    obtain ⟨a,ha',hi'⟩ := mem_closure_iff.mp hy' _ (P.region_open j) (hr' (hmem y hy he₀))
    exact disjoint_left.mp (P.disjoint hij) hi' ha'
  have hw₀ : H w ≠ 0 := by
    have ht' := (ha hw.2).2.1
    rw [e.left_inv hw.1] at ht'
    exact mt ht'.mp ((P.moving hp w).mp ⟨_,hwj⟩).2
  rcases hw₀.lt_or_gt with hn|hp'
  · exact .inl ((avoid (Iio 0) (convex_Iio _) (by simp) hn).mono fun _ a h => not_lt.mp (a h))
  · exact .inr ((avoid (Ioi 0) (convex_Ioi _) (by simp) hp').mono fun _ a h => not_lt.mp (a h))

theorem Fan.transverse {B : ℂ → ℂ} (hp : P.Equilibria X)
    (h : AnalyticAt ℝ H z) (hd : fderiv ℝ H z = normalCLM v) (hv : v ≠ 0)
    (hz : ‖z‖ ∈ Ioo 0 r) (he : ∀ᶠ y in 𝓝 z, H y = 0 ↔ X y = 0)
    (hx : X z = 0) (hb : normalCLM v (B z) ≠ 0) (i : P.Cut) :
    TransverseAt B (P.region i) z := by
  obtain ⟨a,b,hab,ha,hb'⟩ := P.two_frontiers hp (norm_pos_iff.mp hz.1) hz.2 hx
  have hj : ∃ j : P.Cut, i ≠ j ∧ z ∈ closure (P.region j) := by
    by_cases hia : i = a
    · exact ⟨b,hia.symm ▸ hab,hb'.1⟩
    exact ⟨a,hia,ha.1⟩
  obtain ⟨j,hij,hj⟩ := hj
  have h₀ := he.self_of_nhds.mpr hx
  rcases Fan.opposite hp hij h hd hv hz he hj with hg|hg
  · exact ⟨H,h.differentiableAt,h₀,hg,by rw [hd]; exact hb⟩
  refine ⟨-H,h.differentiableAt.neg,by simp [h₀],hg.mono fun _ hh hv =>
    neg_nonneg.mpr (hh hv),?_⟩
  rw [fderiv_neg,hd,neg_apply]
  exact neg_ne_zero.mpr hb

end Plane.Sector
