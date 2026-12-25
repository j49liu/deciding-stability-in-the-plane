import Plane.WindingTrap
import Plane.CycleSound
import Plane.FlowAnnulus

/-! # A periodic trajectory separates the poles -/
namespace Plane.Winding
open Set Filter Topology Metric Evolution
variable {T : ℝ} {γ : ℝ → ℂ}

theorem local_sign (ht : 0 ≤ T) (hc : ContinuousOn γ (Icc 0 T))
    (he : γ 0 = γ T) {x : ℂ} (hx : x ∉ γ '' Icc 0 T) :
    ∀ᶠ y in 𝓝 x, Null T (fun t => γ t - y) ↔ Null T (fun t => γ t - x) := by
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp
    ((isCompact_Icc.image_of_continuousOn hc).isClosed.isOpen_compl.mem_nhds hx)
  filter_upwards [ball_mem_nhds x hε] with y hy
  have h (u v : ℂ) (hu : u ∈ ball x ε) (hv : v ∈ ball x ε)
      (hh : Null T (fun t => γ t - v)) : Null T (fun t => γ t - u) := by
    let δ (r : ℝ) := (1-r) • u + r • v
    have hp := path ht zero_le_one hc (δ := δ) (by unfold δ; fun_prop) he (by
      intro t h₁ r h₂ he'
      have hm := convex_ball x ε hu hv (sub_nonneg.mpr h₂.2) h₂.1 (by ring)
      exact hs hm ⟨t,h₁,he'⟩) (by simpa [δ])
    simpa [δ] using hp
  exact ⟨h x y (mem_ball_self hε) hy,h y x hy (mem_ball_self hε)⟩

variable {f b : Evolution ℂ} {F : ℂ → ℂ}

theorem separates (hr : f.Reverses b) (hf : f.ForwardComplete)
    (hd : f.Solves F) (hF : Continuous F) (hn : ∀ z, z ≠ 0 → F z ≠ 0)
    (hp : f.Cycles.Nonempty) : f.SeparatesPoles := by
  classical
  obtain ⟨x,hx⟩ := hp
  obtain ⟨U,hU,hu,he⟩ := hx.2
  obtain ⟨t,_,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hU.le⟩
    (continuous_run hu).norm
  let R := ‖f.run x t‖ + 1
  have hb : ∀ s ≥ 0, ‖f.run x s‖ < R :=
    Plane.Cycle.repeat_inside (f := f) (U := {y | ‖y‖ < R}) hU he
      (fun s h => ⟨hf _ _ h.1,show ‖f.run x s‖ < R from (show ‖f.run x s‖ ≤ ‖f.run x t‖ from hm h).trans_lt (lt_add_one _)⟩)
  obtain ⟨T,ht,hT,hz⟩ := surrounds hr (hf x) hd hF (fun z h _ => hn z h) hx.1 hx.2 hb
  let S := f.run x '' Icc 0 T
  have hc := continuous_run (hf x _ ht.le)
  have hs : IsClosed S := (isCompact_Icc.image_of_continuousOn hc).isClosed
  have hne : S.Nonempty := ⟨_,0,left_mem_Icc.mpr ht.le,rfl⟩
  have hs' : S ⊆ f.Cycles := by
    rintro _ ⟨s,h,rfl⟩
    exact hr.forward_cycle hf hx h.1
  let P (y : ℂ) := Null T (fun t => f.run x t - y)
  let ρ (y : ℂ) := if P y then infDist y S else -infDist y S
  have he' := (f.start x).trans hT.symm
  have pos (y) (hy : y ∉ S) : 0 < infDist y S :=
    (infDist_pos_iff_notMem_closure hne).mp (by rwa [hs.closure_eq])
  have ha (y) : |ρ y| = infDist y S := by
    unfold ρ
    split <;> simp [abs_of_nonneg infDist_nonneg]
  refine ⟨ρ,continuous_iff_continuousAt.mpr ?_,?_,⟨R,?_⟩,?_⟩
  · intro y
    have hc' := (continuous_infDist_pt S).continuousAt (x := y)
    by_cases hy : y ∈ S
    · have h0 : ρ y = 0 := abs_eq_zero.mp ((ha _).trans (infDist_zero_of_mem hy))
      rw [ContinuousAt,h0,tendsto_zero_iff_abs_tendsto_zero]
      simpa only [Function.comp_def,ha,infDist_zero_of_mem hy] using hc'.tendsto
    have hh : ∀ᶠ z in 𝓝 y, P z ↔ P y := local_sign ht.le hc he' hy
    by_cases h : P y
    · exact hc'.congr_of_eventuallyEq (hh.mono fun z he => ite_eq_left (he.mpr h))
    exact hc'.neg.congr_of_eventuallyEq (hh.mono fun z he => ite_eq_right (mt he.mp h))
  · have h : ¬P 0 := by simpa [P] using hz
    rw [show ρ 0 = -infDist 0 S from ite_eq_right h]
    exact neg_neg_of_pos (pos 0 (fun h' => (hs' h').1 rfl))
  · intro y hy
    have h : P y := outside ht.le hc he' (fun _ h => (hb _ h.1).trans hy)
    rw [show ρ y = infDist y S from ite_eq_left h]
    refine pos y ?_
    rintro ⟨s,hh,rfl⟩
    exact hy.not_ge (hb _ hh.1).le
  · intro y hy
    apply hs'
    by_contra hn'
    have hh := ha y
    rw [hy,abs_zero] at hh
    exact (pos y hn').ne hh

end Plane.Winding
