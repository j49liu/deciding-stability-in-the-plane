import Plane.SphereFlow

/-! # Directional half-orbits in the northern chart -/
noncomputable section
namespace Plane.Sphere.Charts
open Evolution AlgebraicSeries Set Filter Topology

private theorem inv_direction (z : ℂ) :
    ‖invPoint z‖⁻¹ • invPoint z = ‖z‖⁻¹ • z := by
  rw [invPoint_norm,inv_inv,invPoint_def,smul_smul]
  by_cases hz : z = 0
  · simp [hz]
  have hn := norm_ne_zero_iff.mpr hz
  congr 1
  field_simp

variable {F : ℂ → ℂ} (h : Charts F)

private theorem inverse_orbit {x : ℂ} (hx : x ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => invPoint (h.forward.run x s))
      (invField (-F) (invPoint (h.forward.run x t))) t :=
  invPoint_hasDerivAt (X := -F) (by
    simpa only [Pi.neg_apply,neg_neg] using h.forward_solves x t ht (h.complete_forward x t ht))
    (h.reverse.nonzero hx ht (h.complete_forward x t ht))

theorem incoming_iff :
    Characteristic (invField (-F)) ↔
      ∃ x, x ≠ 0 ∧ h.forward.Escapes x ∧ h.forward.HasDirection x := by
  constructor
  · rintro ⟨γ,w,hw,hg,hd,hr⟩
    obtain ⟨T,hT⟩ := eventually_atTop.mp hr
    let x := invPoint (γ T)
    have hx : x ≠ 0 := invPoint_zero_iff.not.mpr (hT T le_rfl).1
    let u (t : ℝ) := T+t
    have hu : Tendsto u atTop atTop := tendsto_atTop_add_const_left atTop T tendsto_id
    have hs : ODE.Solves (invField (-F)) (γ T) (γ ∘ u) := by
      refine ⟨by simp [u],fun t ht => ?_⟩
      have he : HasDerivAt u 1 t := (hasDerivAt_id' t).const_add _
      have hh := (hT (u t) (le_add_of_nonneg_right ht)).2.scomp t he
      simpa only [Function.comp_apply,one_smul] using
        (hh.hasDerivWithinAt (s := Ici (0:ℝ)))
    have hp : ODE.Solves (invField (-F)) (γ T)
        (fun t => invPoint (h.forward.run x t)) :=
      ⟨by simp [h.forward.start,x],fun t ht =>
        (h.inverse_orbit hx ht).hasDerivWithinAt⟩
    have he : ∀ᶠ t in atTop, γ (u t) = invPoint (h.forward.run x t) :=
      (eventually_ge_atTop (0:ℝ)).mono fun _ ht => hs.unique hp h.north.locallyLipschitz ht
    refine ⟨x,hx,⟨h.complete_forward x,?_⟩,w,hw,?_⟩
    · have ht : Tendsto (fun t => ‖γ (u t)‖) atTop (𝓝[>] (0:ℝ)) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨by simpa [Function.comp_def] using (hg.comp hu).norm,?_⟩
        exact (hu.eventually hr).mono fun t h => norm_pos_iff.mpr h.1
      apply (tendsto_inv_nhdsGT_zero.comp ht).congr'
      filter_upwards [he] with t ht
      simp [ht]
    apply (hd.comp hu).congr'
    filter_upwards [he] with t ht
    simp only [Function.comp_apply,ht,inv_direction,Directions]
  rintro ⟨x,hx,he,w,hw,hd⟩
  refine ⟨_,w,hw,invPoint_tendsto he.2,?_,?_⟩
  · simpa only [inv_direction] using! hd
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact ⟨invPoint_zero_iff.not.mpr (h.reverse.nonzero hx ht (he.1 t ht)),
    h.inverse_orbit hx ht⟩

theorem pole_tests_iff :
    PoleTests h.forward h.backward ↔
      ¬ Characteristic (-F) ∧ ¬ Characteristic (invField (-F)) := by
  rw [h.outgoing,h.incoming_iff]
  constructor
  · intro h
    exact ⟨fun ⟨x,hx,ha,hd⟩ => h.outgoing x hx ha hd,
      fun ⟨x,hx,he,hd⟩ => h.incoming x hx he hd⟩
  rintro ⟨ho,hi⟩
  exact ⟨fun x hx ha hd => ho ⟨x,hx,ha,hd⟩,fun x hx he hd => hi ⟨x,hx,he,hd⟩⟩

end Plane.Sphere.Charts
