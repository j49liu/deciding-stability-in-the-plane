import Plane.PunctureField

/-! # All periodic orbits in the inverse-square family -/

noncomputable section
namespace Plane.Puncture
open Set Filter Topology Plane.ODE Plane.Radial Interpolation
variable {R : ℕ → ℕ → Prop} (w : Schedule R) (e : ℕ) {A : ℝ → ℝ}
    {z : ℂ} {X : ℝ → ℂ}

theorem rate (h : Solves (field A) z X) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => ‖X t‖^2)
      (2 * A (‖X t‖^2) * ‖X t‖^2) (Ici 0) t := by
  have hx := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)
  have hy := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)
  convert! (hx.pow 2).add (hy.pow 2) using 1
  · funext s
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [sq]
  · simp [field,Complex.sq_norm,Complex.normSq_apply]; ring

theorem increasing (h : Solves (field (flat w e)) z X) :
    MonotoneOn (fun t => ‖X t‖^2) (Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (h.2.continuousOn.norm.pow 2) (fun x hx =>
      (rate h x (interior_subset hx)).mono interior_subset)
    (fun _ _ => mul_nonneg (mul_nonneg zero_le_two (sign w e _)) (sq_nonneg _))

theorem decreasing (h : Solves (field (-flat w e)) z X) :
    AntitoneOn (fun t => ‖X t‖^2) (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (h.2.continuousOn.norm.pow 2) (fun x hx =>
      (rate h x (interior_subset hx)).mono interior_subset)
    (fun _ _ => mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two (neg_nonpos.mpr (sign w e _))) (sq_nonneg _))

theorem rotates (hz : A (‖z‖^2) = 0) :
    Solves (field A) z (fun t => z * Complex.exp (t * Complex.I)) := by
  obtain ⟨u,hu,he⟩ := direction z
  have hl : line A ‖z‖ = 0 := by simp [line,hz]
  have ht := lift hu (Scalar.constant_trajectory hl)
  convert! ht using 1
  · exact he.symm
  · funext t
    unfold spin
    rw [mul_right_comm,he]

def periodic (A : ℝ → ℝ) (z : ℂ) :=
  ∃ X, Solves (field A) z X ∧ ∃ t : ℝ, 0 < t ∧ X t = z

theorem periodic_iff (hz : z ≠ 0) (ha : A = flat w e ∨ A = -flat w e) :
    periodic A z ↔ ∃ n : ℕ, (‖z‖^2)⁻¹ = 2*(n:ℝ)+1 ∧ ¬ R e n := by
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
  rw [← missing w e hp]
  have heq : A (‖z‖^2) = 0 ↔ flat w e (‖z‖^2) = 0 := by
    rcases ha with rfl|rfl <;> simp
  rw [← heq]
  constructor
  · rintro ⟨X,hX,t,ht,h⟩
    have he : (fun s => ‖X s‖^2) =ᶠ[𝓝[≥] (0:ℝ)] fun _ => ‖z‖^2 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
        with s hs hs'
      rcases ha with rfl|rfl
      · have hm := increasing w e hX
        exact le_antisymm
          (by simpa [h] using hm hs (show t ∈ Ici (0:ℝ) from ht.le) (le_of_lt hs'))
          (by simpa [hX.1] using hm (self_mem_Ici : (0:ℝ) ∈ Ici 0) hs hs)
      · have hm := decreasing w e hX
        exact le_antisymm
          (by simpa [hX.1] using hm (self_mem_Ici : (0:ℝ) ∈ Ici 0) hs hs)
          (by simpa [h] using hm hs (show t ∈ Ici (0:ℝ) from ht.le) (le_of_lt hs'))
    have hd := rate hX 0 le_rfl
    have hc := (hasDerivAt_const (0:ℝ) (‖z‖^2)).hasDerivWithinAt.congr_of_eventuallyEq
      he (by simp [hX.1])
    have hh := (hd.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      (hc.derivWithin (uniqueDiffWithinAt_Ici _))
    rw [hX.1] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hp.ne')).resolve_left (by norm_num)
  · intro h
    exact ⟨_,rotates h,2*Real.pi,Real.two_pi_pos,by simp [Complex.exp_two_pi_mul_I]⟩

end Plane.Puncture
