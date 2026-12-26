import Plane.ResolveCenter
import Plane.ResolveShift

/-!
# The zero germ of a marked branch

A second vertical zero forces another zero of each successive derivative
strictly between that point and the graph. The m-th derivative of one
component stays nonzero on a rectangle about the center.
-/
noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries Filter Set Topology

private theorem repeated_rolle {m : ℕ} {r u v : ℝ} {f : ℝ → ℝ}
    (hu : u ∈ Ioo (-r) r) (hv : v ∈ Ioo (-r) r)
    (hc : ∀ j < m, ContinuousOn (iteratedDeriv j f) (Ioo (-r) r))
    (hz : ∀ j < m, iteratedDeriv j f u = 0)
    (hm : ∀ w ∈ Ioo (-r) r, iteratedDeriv m f w ≠ 0) (he : f v = 0) : v = u := by
  by_contra hne
  have step (j : ℕ) (hj : j ≤ m) :
      ∃ w ∈ Ioo (-r) r, w ≠ u ∧ iteratedDeriv j f w = 0 := by
    induction j with
    | zero => exact ⟨v,hv,hne,by simpa using he⟩
    | succ j ih =>
      obtain ⟨w,hw,hn,he⟩ := ih (by omega)
      have hlt : j < m := hj
      simp only [iteratedDeriv_succ]
      rcases lt_or_gt_of_ne hn with h|h
      · have hs : Icc w u ⊆ Ioo (-r) r :=
          fun _ ht => ⟨hw.1.trans_le ht.1,ht.2.trans_lt hu.2⟩
        obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_zero h ((hc j hlt).mono hs)
          (he.trans (hz j hlt).symm)
        exact ⟨t,hs (Ioo_subset_Icc_self ht),ht.2.ne,ht'⟩
      have hs : Icc u w ⊆ Ioo (-r) r :=
        fun _ ht => ⟨hu.1.trans_le ht.1,ht.2.trans_lt hw.2⟩
      obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_zero h ((hc j hlt).mono hs)
        ((hz j hlt).trans he.symm)
      exact ⟨t,hs (Ioo_subset_Icc_self ht),ht.1.ne',ht'⟩
  obtain ⟨w,hw,_,he⟩ := step m le_rfl
  exact hm w hw he

variable {A : Jet} {F : GermMap} {ψ : ℝ → ℝ} {m : ℕ} {k : Fin 2}

theorem Expansion.zero_graph (h : Expansion A F) (hm : 0 < m)
    (hψ : AnalyticAt ℝ ψ 0) (h0 : ψ 0 = 0)
    (hlo : ∀ k j, j < m → ∀ᶠ x in 𝓝 (0:ℝ), along F k j ψ x = 0)
    (hne : iteratedDeriv m (fun y => F ![0,y] k) 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0:Pt), F z = 0 ↔ z 1 = ψ (z 0) := by
  have hu : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i : Fin 2, ∀ j < m, along F i j ψ x = 0 := by
    apply eventually_all.mpr
    intro i
    exact (eventually_all_finite (finite_Iio m)).mpr (hlo i)
  have hc : ∀ᶠ w in 𝓝 (0:Pt), ∀ j < m, ContinuousAt
      (fun p : Pt => iteratedDeriv j (fun y => F ![p 0,y] k) (p 1)) w :=
    (eventually_all_finite (finite_Iio m)).mpr fun j _ =>
      (h.partial_analytic k j).eventually_continuousAt
  have hi : ∀ᶠ w in 𝓝 (0:Pt), iteratedDeriv m (fun y => F ![w 0,y] k) (w 1) ≠ 0 :=
    (h.partial_analytic k m).continuousAt.tendsto.eventually_ne hne
  obtain ⟨r,hr,hbox⟩ := Metric.eventually_nhds_iff.mp (hc.and hi)
  have hx : Tendsto (fun z : Pt => z 0) (𝓝 0) (𝓝 0) := (continuous_apply 0).continuousAt
  have hy : Tendsto (fun z : Pt => z 1) (𝓝 0) (𝓝 0) := (continuous_apply 1).continuousAt
  have hp : Tendsto (fun z : Pt => ψ (z 0)) (𝓝 0) (𝓝 0) :=
    by simpa [h0,Function.comp_def] using hψ.continuousAt.tendsto.comp hx
  have hI := Ioo_mem_nhds (neg_lt_zero.mpr hr) hr
  filter_upwards [hx.eventually hu,hx.eventually_mem hI,hy.eventually_mem hI,hp.eventually_mem hI]
    with z hz hz₀ hz₁ hw
  have eq : (![z 0,z 1] : Pt) = z := by funext i; fin_cases i <;> rfl
  have bound (y : ℝ) (hy : y ∈ Ioo (-r) r) : dist (![z 0,y] : Pt) 0 < r := by
    rw [dist_zero_right,norm_point,max_lt_iff]
    exact ⟨abs_lt.mpr hz₀,abs_lt.mpr hy⟩
  constructor
  · intro he
    apply repeated_rolle (f := fun y => F ![z 0,y] k) (m := m) hw hz₁ _
      (hz k) (fun y hy => (hbox (bound y hy)).2) (by rw [eq,he]; rfl)
    intro j hj y hy
    have ht : ContinuousAt (fun v => (![z 0,v] : Pt)) y := by
      apply continuousAt_pi.mpr
      intro i
      fin_cases i
      · exact continuousAt_const
      · exact continuousAt_id
    exact (((hbox (bound y hy)).1 j hj).comp (f := fun v => (![z 0,v] : Pt)) ht).continuousWithinAt
  intro he
  funext i
  have hh := hz i 0 hm
  change F z i = 0
  simpa only [along,iteratedDeriv_zero,← he,eq] using hh

end Plane.Resolve
