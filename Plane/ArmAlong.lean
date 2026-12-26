import Plane.MarkTrace
import Plane.MarkFactorTip

/-!
# Derivative tests on a graph at a free point

Away from the exceptional axis the removed scalar factor is a unit.
Its vertical order is zero there. Analyticity along the graph extends
the resulting vanishing identities to the origin.
-/
noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries Filter Topology

variable {A : Jet} {F N : GermMap} {ψ : ℝ → ℝ} {m : ℕ}

private theorem Exceptional.free_factor (h : Exceptional (some false) N F) :
    ∃ (a : ℕ) (U : Pt → ℝ), AnalyticAt ℝ U 0 ∧ U 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0:Pt), N z = (z 0 ^ a * U z) • F z := by
  obtain ⟨a, t, U, _, ht, hu, hn, he⟩ := h
  specialize ht (by decide)
  subst t
  exact ⟨a, U, hu, hn, by simpa using he⟩

private theorem Exceptional.order (h : Exceptional (some false) N F)
    (hf : Expansion A F) (ha : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) (k : Fin 2) (m : ℕ) :
    ∀ᶠ x in 𝓝 (0:ℝ),
      let V := fun G : GermMap => ∀ j < m, along G k j ψ x = 0
      (V F → V N) ∧ (x ≠ 0 → V N → V F) := by
  obtain ⟨a, U, hu, hn, he⟩ := h.free_factor
  have ht := graph_near ha hz
  filter_upwards [ht.eventually he.eventually_nhds, ht.eventually hu.eventually_analyticAt,
    ht.eventually hf.analytic.eventually_analyticAt, ht.eventually (hu.continuousAt.eventually_ne hn)]
    with x hx hU hF hne
  let u (y : ℝ) := x ^ a * U ![x,y]
  let f (y : ℝ) := F ![x,y] k
  let g (y : ℝ) := N ![x,y] k
  have hy : AnalyticAt ℝ (fun y : ℝ => (![x,y] : Pt)) (ψ x) := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact analyticAt_id
  have hau : AnalyticAt ℝ u (ψ x) :=
    analyticAt_const.mul (hU.comp_of_eq hy rfl)
  have haf : AnalyticAt ℝ f (ψ x) :=
    ((proj k).analyticAt _).comp (hF.comp_of_eq hy rfl)
  have hgf : g =ᶠ[𝓝 (ψ x)] u * f := by
    filter_upwards [hy.continuousAt.tendsto.eventually hx] with y h'
    exact congrFun h' k
  have hag := (hau.mul haf).congr hgf.symm
  let V (a : ℝ → ℝ) := ∀ j < m, iteratedDeriv j a (ψ x) = 0
  change (V f → V g) ∧ (x ≠ 0 → V g → V f)
  unfold V
  rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero haf,
    ← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hag,
    analyticOrderAt_congr hgf, analyticOrderAt_mul hau haf]
  refine ⟨fun h' => h'.trans le_add_self, fun h' => ?_⟩
  have hv : u (ψ x) ≠ 0 := mul_ne_zero (pow_ne_zero a h') hne
  rw [analyticOrderAt_eq_zero.mpr (.inr hv), zero_add]
  exact id

theorem Exceptional.vanish_iff (h : Exceptional (some false) N F)
    (hf : Expansion A F) (ha : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) (m : ℕ) :
    (∀ k j, j < m → ∀ᶠ x in 𝓝 (0:ℝ), along N k j ψ x = 0) ↔
      (∀ k j, j < m → ∀ᶠ x in 𝓝 (0:ℝ), along F k j ψ x = 0) := by
  constructor
  · intro hn k j hj
    have hv : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i < m, along N k i ψ x = 0 :=
      (eventually_all_finite (Set.finite_Iio m)).mpr (hn k)
    have hw : ∀ᶠ x in 𝓝[≠] (0:ℝ), along F k j ψ x = 0 := by
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [hv, h.order hf ha hz k m] with x hx h' using
        fun h0 => h'.2 h0 hx j hj
    refine (hf.along_analytic ha hz k j).eventually_eq_zero_or_eventually_ne_zero.resolve_right ?_
    intro h'
    obtain ⟨x,hx,hx'⟩ := (hw.and h').exists
    exact hx' hx
  · intro hh k j hj
    have hv : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i < m, along F k i ψ x = 0 :=
      (eventually_all_finite (Set.finite_Iio m)).mpr (hh k)
    filter_upwards [hv, h.order hf ha hz k m] with x hx h' using h'.1 hx j hj

theorem Mark.named (hm : Mark A F m ψ) (hf : Expansion A F)
    (h : Exceptional (some false) N F) :
    ∃ (a j : ℕ) (k : Fin 2) (P : Pt → ℝ), AnalyticAt ℝ P 0 ∧
      (∀ᶠ z in 𝓝 (0:Pt), iteratedDeriv j (fun y => N ![z 0,y] k) (z 1) = z 0 ^ a * P z) ∧
      deriv (fun y => P ![0,y]) 0 ≠ 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ), P ![x,ψ x] = 0 := by
  obtain ⟨r, U, hu, hn, he⟩ := h.free_factor
  obtain ⟨a, j, k, P, φ, hp, hq, hd, ha, hz, hr, hw⟩ := hm.tip hf hu hn he
  refine ⟨a, j, k, P, hp, hq, hd, ?_⟩
  have ht := graph_near ha hz
  filter_upwards [hr, hw, ht.eventually he, ht.eventually (hm.graph hf),
    ht.eventually (hu.continuousAt.eventually_ne hn)] with x hx hg hx' hF hU
  have hφ : φ x = ψ x := by
    by_cases h₀ : x = 0
    · rw [h₀, hz, hm.zero]
    rw [hx'] at hg
    exact hF.mp ((smul_eq_zero.mp hg).resolve_left (mul_ne_zero (pow_ne_zero r h₀) hU))
  rwa [← hφ]

end Plane.Resolve
