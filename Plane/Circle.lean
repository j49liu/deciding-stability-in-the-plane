import Plane.Profile

/-! # At most one periodic circle
Here a return means a return of a nonzero point in positive time.
The field has no nonzero equilibrium. The argument uses actual forward
solutions, without a global flow hypothesis.
-/
noncomputable section
namespace Plane.Interpolation
open Plane.ODE Plane.Radial Set Filter Topology
variable {R : ℕ → ℕ → Prop} (w : Schedule R) (e : ℕ)

def vector := field (-profile w e)

theorem exists_forward (z : ℂ) : ∃ X, Solves (vector w e) z X := by
  obtain ⟨u,hu,hz⟩ := direction z
  have hl := line_lip (A := -profile w e) (smooth w e).neg
  have hs : line (-profile w e) ‖z‖ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (positive _ _ _)) (norm_nonneg z)
  obtain ⟨γ,hγ⟩ := Scalar.exists_trajectory_of_trap hl (a := 0) (by simp [line]) hs
    (x := ‖z‖) ⟨norm_nonneg _,le_rfl⟩
  exact ⟨_,hz ▸ lift hu hγ⟩

theorem basin {z : ℂ} (hz : ‖z‖ < 1) : Basin (vector w e) z := by
  apply basin_lift
  apply Scalar.mem_basin_of_sign (line_lip (A := -profile w e) (smooth w e).neg)
    (by simp [line])
  intro y hy hy'
  apply (inward hy).mpr
  apply neg_neg_of_pos
  refine lt_of_le_of_ne (positive w e _) ?_
  intro h
  obtain ⟨n,hn,_⟩ := (zeros w e (sq_pos_of_ne_zero hy)).mp h.symm
  rw [abs_of_nonneg (norm_nonneg _)] at hy'
  nlinarith [sq_abs y,abs_nonneg y,show 0 ≤ (n:ℝ) by positivity]

theorem rate {z : ℂ} {X : ℝ → ℂ} (h : Solves (vector w e) z X)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (fun t => ‖X t‖^2)
    (-2 * profile w e (‖X t‖^2) * ‖X t‖^2) (Ici 0) t := by
  obtain ⟨u,hu,hz⟩ := direction z
  have ha : ContDiff ℝ 1 (-profile w e) := (smooth w e).neg
  have hs : line (-profile w e) ‖z‖ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (positive _ _ _)) (norm_nonneg z)
  obtain ⟨γ,hγ⟩ := Scalar.exists_trajectory_of_trap (line_lip ha)
    (a := 0) (by simp [line]) hs (x := ‖z‖) ⟨norm_nonneg _,le_rfl⟩
  have he := h.unique (show Solves (vector w e) z (spin u γ) from hz ▸ lift hu hγ)
    (regular ha).locallyLipschitz
  have hh : EqOn (fun s => ‖X s‖^2) (γ^2) (Ici 0) := by
    intro s h'
    simp [he h',norm_spin hu]
  have hd := ((hγ.2 t ht).pow 2).congr hh (hh ht)
  convert! hd using 1
  rw [he ht,norm_spin hu,sq_abs]
  simp [line]
  ring

theorem monotone_radius {z : ℂ} {X : ℝ → ℂ} (h : Solves (vector w e) z X) :
    AntitoneOn (fun t => ‖X t‖^2) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (h.2.continuousOn.norm.pow 2) (fun x hx => (rate w e h x
      (interior_subset hx)).mono interior_subset) ?_
  exact fun _ _ => mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (positive w e _)) (sq_nonneg _)

def returns (z : ℂ) := ∃ X, Solves (vector w e) z X ∧ ∃ t : ℝ, 0 < t ∧ X t = z

theorem rotates {z : ℂ} (hz : profile w e (‖z‖^2) = 0) :
    Solves (vector w e) z (fun t => z * Complex.exp (t * Complex.I)) := by
  obtain ⟨u,hu,he⟩ := direction z
  have hl : line (-profile w e) ‖z‖ = 0 := by simp [line,hz]
  have ht := lift hu (Scalar.constant_trajectory hl)
  convert! ht using 1
  · exact he.symm
  · funext t
    unfold spin
    rw [mul_right_comm,he]

set_option maxHeartbeats 450000 in
theorem return_iff {z : ℂ} (hz : z ≠ 0) :
    returns w e z ↔ ∃ n : ℕ, ‖z‖^2 = 2*(n:ℝ)+1 ∧ ¬ R e n := by
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
  rw [← zeros w e hp]
  constructor
  · rintro ⟨X,hX,t,ht,h⟩
    have ha := monotone_radius w e hX
    have he : (fun s => ‖X s‖^2) =ᶠ[𝓝[≥] (0:ℝ)] fun _ => ‖z‖^2 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
        with s hs hs'
      exact le_antisymm (by simpa [hX.1] using ha (self_mem_Ici : (0:ℝ) ∈ Ici 0) hs hs)
        (by simpa [h] using ha hs (show t ∈ Ici (0:ℝ) from ht.le) (le_of_lt hs'))
    have hd := rate w e hX 0 le_rfl
    have hc := (hasDerivAt_const (0:ℝ) (‖z‖^2)).hasDerivWithinAt.congr_of_eventuallyEq
      he (by simp [hX.1])
    have hh := (hd.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      (hc.derivWithin (uniqueDiffWithinAt_Ici _))
    rw [hX.1] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hp.ne')).resolve_left (by norm_num)
  · intro h
    exact ⟨_,rotates w e h,2*Real.pi,Real.two_pi_pos,by simp [Complex.exp_two_pi_mul_I]⟩

end Plane.Interpolation
