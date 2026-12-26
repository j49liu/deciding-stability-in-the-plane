import Plane.PoleRays
import Plane.AlgebraicCharacteristic

/-!
# The two forbidden characteristics in the polynomial charts

The test at the origin follows the negative field. The test at infinity
uses the positive inverted chart. Inversion does not reverse time in that
chart, and it preserves the unit direction. For the converse at infinity,
ODE uniqueness identifies a shifted characteristic with the inversion of
a complete forward orbit.
-/
noncomputable section
namespace Plane.Evolution.PolynomialChart
open AlgebraicSeries Set Filter Topology

variable {d : ℕ} {C : ℕ → ℕ → ℂ}

theorem Unique.field_isolated (h : Unique d C) : Cycle.Isolated (field d C) :=
  ⟨1,one_pos,fun z hz _ => mt (plane_eq_zero_iff _ _ _).mp (h z hz)⟩

theorem Unique.infinity_isolated (h : Unique d C) :
    Cycle.Isolated (infinity d (forms C)) :=
  ⟨1,one_pos,fun w hw _ => mt (infinity_eq_zero_iff (forms_homogeneous C d) hw).mp
    (h (invPoint w) (invPoint_zero_iff.not.mpr hw))⟩

theorem outgoing_iff (d : ℕ) (C : ℕ → ℕ → ℂ) :
    Characteristic (-field d C) ↔
      ∃ x, x ≠ 0 ∧ (backward d C).Attracted x ∧ (backward d C).HasDirection x :=
  characteristic_iff (reverse d C).symm (solves_backward d C)
    (LocalFlow.realizes (regular d C).neg (by simp [zero]))

private theorem inv_direction (z : ℂ) :
    ‖invPoint z‖⁻¹ • invPoint z = ‖z‖⁻¹ • z := by
  rw [invPoint_norm,inv_inv,invPoint_def,smul_smul]
  by_cases hz : z = 0
  · simp [hz]
  have hn := norm_ne_zero_iff.mpr hz
  congr 1
  field_simp

private theorem inverse_orbit {x : ℂ} (hx : x ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => invPoint ((forward d C).run x s))
      (infinity d (forms C) (invPoint ((forward d C).run x t))) t :=
  transition_derivative (forms_homogeneous C d)
    (solves_forward d C x t ht (complete_forward d C x t ht))
    ((reverse d C).nonzero hx ht (complete_forward d C x t ht))

theorem incoming_iff (d : ℕ) (C : ℕ → ℕ → ℂ) :
    Characteristic (infinity d (forms C)) ↔
      ∃ x, x ≠ 0 ∧ (forward d C).Escapes x ∧ (forward d C).HasDirection x := by
  constructor
  · rintro ⟨γ,w,hw,hg,hd,hr⟩
    obtain ⟨T,hT⟩ := eventually_atTop.mp hr
    let x := invPoint (γ T)
    have hx : x ≠ 0 := invPoint_zero_iff.not.mpr (hT T le_rfl).1
    let u (t : ℝ) := T+t
    have hu : Tendsto u atTop atTop := tendsto_atTop_add_const_left atTop T tendsto_id
    have hs : ODE.Solves (infinity d (forms C)) (γ T) (γ ∘ u) := by
      refine ⟨by simp [u],fun t ht => ?_⟩
      have he : HasDerivAt u 1 t := (hasDerivAt_id' t).const_add _
      have hh := (hT (u t) (le_add_of_nonneg_right ht)).2.scomp t he
      simpa only [Function.comp_apply,one_smul] using
        (hh.hasDerivWithinAt (s := Ici (0:ℝ)))
    have hp : ODE.Solves (infinity d (forms C)) (γ T)
        (fun t => invPoint ((forward d C).run x t)) :=
      ⟨by simp [(forward d C).start,x],fun t ht =>
        (inverse_orbit hx ht).hasDerivWithinAt⟩
    have ha : ContDiff ℝ 1 (infinity d (forms C)) :=
      contDiff_iff_contDiffAt.mpr fun z => (binary_charts C d z).2.1.contDiffAt
    have he : ∀ᶠ t in atTop, γ (u t) = invPoint ((forward d C).run x t) :=
      (eventually_ge_atTop (0:ℝ)).mono fun _ h => hs.unique hp ha.locallyLipschitz h
    refine ⟨x,hx,⟨complete_forward d C x,?_⟩,w,hw,?_⟩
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
  exact ⟨invPoint_zero_iff.not.mpr ((reverse d C).nonzero hx ht (he.1 t ht)),
    inverse_orbit hx ht⟩

theorem pole_tests_iff (d : ℕ) (C : ℕ → ℕ → ℂ) :
    PoleTests (forward d C) (backward d C) ↔
      ¬ Characteristic (-field d C) ∧ ¬ Characteristic (infinity d (forms C)) := by
  rw [outgoing_iff,incoming_iff]
  constructor
  · intro h
    exact ⟨fun ⟨x,hx,ha,hd⟩ => h.outgoing x hx ha hd,
      fun ⟨x,hx,he,hd⟩ => h.incoming x hx he hd⟩
  rintro ⟨ho,hi⟩
  exact ⟨fun x hx ha hd => ho ⟨x,hx,ha,hd⟩,fun x hx he hd => hi ⟨x,hx,he,hd⟩⟩

end Plane.Evolution.PolynomialChart
