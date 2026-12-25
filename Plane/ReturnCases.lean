import Plane.ReturnFlow
import Plane.ReturnSigns

/-!
# Alternatives for a return germ

Analyticity on an interval containing the origin is used only for the linear
rotation case. Elsewhere a hypothesis on the accumulation of fixed points
is needed because analyticity on the open interval does not imply analyticity
at the endpoint.
-/

namespace Plane.Return
open Filter Set Topology

variable {P Q : ℝ → ℝ} {a b : ℝ}

/-- Propagation of the center alternative across the connected return domain. -/
theorem center_or_focus (ha : 0 < a) (hp : AnalyticOnNhd ℝ P (Ico 0 a)) :
    (∀ r ∈ Ioo 0 a, P r = r) ∨ Near fun r => P r ≠ r := by
  have h0 : 0 ∈ Ico 0 a := ⟨le_rfl,ha⟩
  rcases (hp 0 h0).eventually_eq_or_eventually_ne analyticAt_id with h|h
  · have h' := hp.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id isPreconnected_Ico h0 h
    exact Or.inl fun _ hx => h' (Ioo_subset_Ico_self hx)
  · exact Or.inr (near_iff.mpr (h.filter_mono (nhdsGT_le_nhdsNE _)))

/-- On a compact subinterval admitting analytic extension, the nonidentity
alternative gives only finitely many fixed points. -/
theorem analytic_finite (hp : AnalyticOnNhd ℝ P (Icc 0 a)) :
    (∀ r ∈ Ioo 0 a, P r = r) ∨ (Fixed P a).Finite := by
  rcases hp.eqOn_or_eventually_ne_of_preconnected analyticOnNhd_id isPreconnected_Icc with h|h
  · exact Or.inl fun _ hx => h (Ioo_subset_Icc_self hx)
  · right
    exact (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin h).subset
      fun _ hx => ⟨Ioo_subset_Icc_self hx.1, fun h' => h' hx.2⟩

/-- No analytic extension to zero is needed when the isolated fixed points
are separately known to be finite. -/
theorem analytic_alternative (hp : AnalyticOnNhd ℝ P (Ioo 0 a))
    (hi : {r | r ∈ Fixed P a ∧ ∀ᶠ s in 𝓝[≠] r, P s ≠ s}.Finite) :
    (∀ r ∈ Ioo 0 a, P r = r) ∨ (Fixed P a).Finite := by
  by_cases hall : ∀ r ∈ Ioo 0 a, P r = r
  · exact .inl hall
  right
  apply hi.subset
  intro x hx
  refine ⟨hx,?_⟩
  rcases (hp x hx.1).eventually_eq_or_eventually_ne analyticAt_id with h|h
  · have he := hp.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id isPreconnected_Ioo hx.1 h
    exact (hall fun _ hy => he hy).elim
  · exact h

/-- The leading displacement coefficient controls the entire return germ. -/
theorem leading_coefficient {c : ℝ} {n : ℕ}
    (h : Tendsto (fun r => (P r - r) / r ^ n) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    (c < 0 → Near (fun r => P r < r)) ∧ (0 < c → Near (fun r => r < P r)) := by
  constructor
  · intro hc
    rw [near_iff]
    filter_upwards [h.eventually (gt_mem_nhds hc),self_mem_nhdsWithin] with r hr hr'
    have hp : 0 < r ^ n := pow_pos (mem_Ioi.mp hr') _
    exact sub_neg.mp (by simpa using (div_lt_iff₀ hp).mp hr)
  · intro hc
    rw [near_iff]
    filter_upwards [h.eventually (lt_mem_nhds hc),self_mem_nhdsWithin] with r hr hr'
    exact sub_pos.mp ((div_pos_iff_of_pos_right (pow_pos (mem_Ioi.mp hr') _)).mp hr)

theorem Germ.stable_not_attractive (g : Germ P a) :
    LS P ∧ ¬LAS P ↔ Often fun r => P r = r := by
  refine ⟨fun h => ?_,g.accumulation⟩
  by_contra hn
  have ht : Near fun r => P r ≠ r := not_often_iff.mp hn
  rcases g.dichotomy ht with h'|h'
  · exact h.2 (g.las_iff.mpr h')
  · exact (not_often_iff.mpr (h'.imp (q := fun r => ¬P r ≤ r) fun _ hr => not_le.mpr hr))
      (g.ls_iff.mp h.1)

theorem Germ.no_cycles (g : Germ P a) (hne : Near fun r => P r ≠ r) :
    LS P ↔ LAS P := by
  refine ⟨fun hs => by_contra fun hn => ?_,And.left⟩
  exact (not_often_iff.mpr hne) (g.stable_not_attractive.mp ⟨hs,hn⟩)

/-- On the center/focus domain, the joint positive stability test and
the joint negative attraction test both recognize centers. -/
theorem Germ.center_tests (g : Germ P a) (g' : Germ Q b)
    (hc : (∀ r ∈ Ioo 0 a, P r = r) ∨ Near fun r => P r ≠ r)
    (hp : Near fun r => P (Q r) = r) (hq : Near fun r => Q (P r) = r)
    (hp0 : Tendsto P (𝓝[>] 0) (𝓝 0)) (hq0 : Tendsto Q (𝓝[>] 0) (𝓝 0)) :
    ((∀ r ∈ Ioo 0 a, P r = r) ↔ LS P ∧ LS Q) ∧
    ((∀ r ∈ Ioo 0 a, P r = r) ↔ ¬ LAS P ∧ ¬ LAS Q) := by
  have hh : (∀ r ∈ Ioo 0 a, P r = r) ↔ LS P ∧ ¬ LAS P := by
    rw [g.stable_not_attractive]
    refine ⟨fun h => Near.often ⟨a,g.radius,h⟩,fun h => hc.resolve_right ?_⟩
    exact fun hn => not_often_iff.mpr hn h
  rw [g'.dual g hq hp0,← g.dual g' hp hq0]
  exact ⟨hh,hh.trans and_comm⟩

end Plane.Return
