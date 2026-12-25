import Plane.UniformField

/-!
# Semistability and global behavior after Gaussian damping

The exact basin for a field with a missing label is the interior of
the periodic circle. Every solution starting outside approaches the
circle in forward time. These conclusions concern the radii of actual
Cartesian solutions.
-/
noncomputable section
namespace Plane.Interpolation.Uniform
open Plane.Radial Plane.ODE Set Filter Topology

variable {R : ℕ → ℕ → Prop} (w : Schedule R) (e : ℕ)

theorem basin_of_positive {z : ℂ}
    (h : ∀ x : ℝ, 0 < x → x ≤ ‖z‖^2 → 0 < radial w e x) :
    Basin (vector w e) z := by
  apply basin_lift
  apply Scalar.mem_basin_of_sign (line_lip (A := -radial w e) (regular w e).neg)
    (by simp [line])
  intro y hy hy'
  apply (inward hy).mpr
  apply neg_neg_of_pos
  exact h _ (sq_pos_of_ne_zero hy) (by simpa using pow_le_pow_left₀ (abs_nonneg _) hy' 2)

theorem small {z : ℂ} (hz : ‖z‖ ≤ 1/2) : Basin (vector w e) z := by
  apply basin_of_positive
  intro s hs hs'
  refine lt_of_le_of_ne (nonneg w e s) ?_
  intro h
  obtain ⟨n,hn,_⟩ := (zero_iff w e hs).mp h.symm
  nlinarith [norm_nonneg z,Nat.cast_nonneg (α := ℝ) n]

theorem antitone {z : ℂ} {X : ℝ → ℂ} (hx : Solves (vector w e) z X) :
    AntitoneOn (fun t => ‖X t‖) (Ici 0) := by
  by_cases hz : z = 0
  · subst z
    have hc : Solves (vector w e) 0 (fun _ => 0) :=
      ⟨rfl,(isIntegralCurve_const (fun _ => (sole w e _).mpr rfl)).isIntegralCurveOn _⟩
    have he := hx.unique hc (lipschitz w e).locallyLipschitz
    intro a ha b hb _
    simp [he ha,he hb]
  obtain ⟨γ,hγ,hr⟩ := Cross.radii (A := -radial w e) (regular w e).neg (bounded w e) hz hx
  intro a ha b hb hab
  change ‖X b‖ ≤ ‖X a‖
  rw [hr _ ha,hr _ hb]
  have hp : 0 ≤ γ a := (norm_nonneg _).trans_eq (hr a ha)
  exact hγ.upper (line_lip (A := -radial w e) (regular w e).neg)
    (b := γ a) (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (nonneg _ _ _)) hp)
    ha le_rfl hab

private theorem to_circle {r : ℝ} (hr : 0 < r) (hz : radial w e (r^2) = 0)
    (hp : ∀ t : ℝ, r < t → 0 < radial w e (t^2))
    {z : ℂ} (hs : r ≤ ‖z‖) {X : ℝ → ℂ} (hx : Solves (vector w e) z X) :
    Tendsto (fun t => ‖X t‖) atTop (𝓝 r) := by
  have hn := norm_pos_iff.mp (hr.trans_le hs)
  obtain ⟨γ,hγ,hg⟩ := Cross.radii (A := -radial w e) (regular w e).neg (bounded w e) hn hx
  have hl := line_lip (A := -radial w e) (regular w e).neg
  have hmin (t : ℝ) (ht : 0 ≤ t) : r ≤ γ t :=
    hγ.lower hl (by simp [line,hz]) le_rfl (hs.trans_eq hγ.1.symm) ht
  have hmax (t : ℝ) (ht : 0 ≤ t) : γ t ≤ ‖z‖ := by
    rw [← hg t ht]
    simpa [hx.1] using antitone w e hx (self_mem_Ici : (0:ℝ) ∈ Ici 0) ht ht
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (ha.trans_le (hmin _ ht)).trans_eq (hg t ht).symm
  · intro b hb
    obtain ⟨u,hu,hub⟩ := exists_between hb
    have hhit : ∃ s, 0 ≤ s ∧ γ s < u := by
      by_contra! h
      refine hγ.escape_neg hl.continuous (a := u) (b := ‖z‖) ?_
        (fun t ht => ⟨h _ ht,hmax _ ht⟩)
      intro y hy
      have hy' := hu.trans_le hy.1
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hp y hy')) (hr.trans hy')
    obtain ⟨s,hs',h⟩ := hhit
    filter_upwards [eventually_ge_atTop s] with t ht
    exact (antitone w e hx hs' (hs'.trans ht) ht).trans_lt
      ((hg s hs').trans_lt (h.trans hub))

variable (p : Instance)

/-- Once a label is missing, the remaining profile is positive
at every other positive radius. -/
theorem only_zero {r : ℝ} (hr : 0 < r) (hz : radial p.w e (r^2) = 0)
    {s : ℝ} (hs : 0 < s) (hn : s ≠ r^2) : 0 < radial p.w e s := by
  obtain ⟨n,he,ha⟩ := (zero_iff p.w e (sq_pos_of_pos hr)).mp hz
  refine lt_of_le_of_ne (nonneg p.w e s) ?_
  intro h
  obtain ⟨m,h',hb⟩ := (zero_iff p.w e hs).mp h.symm
  have hem : n = m := p.unique e ha hb
  subst m
  exact hn (h'.trans he.symm)

theorem semistable {r : ℝ} (hr : 0 < r) (hz : radial p.w e (r^2) = 0)
    (z : ℂ) : (Basin (vector p.w e) z ↔ ‖z‖ < r) ∧
      (r ≤ ‖z‖ → ∀ X, Solves (vector p.w e) z X →
        Tendsto (fun t => ‖X t‖) atTop (𝓝 r)) := by
  have hout := to_circle p.w e hr hz
    (fun t ht => only_zero e p hr hz (sq_pos_of_pos (hr.trans ht)) (by nlinarith)) (z := z)
  refine ⟨⟨?_,?_⟩,fun h _ hx => hout h hx⟩
  · rintro ⟨X,hX,ht⟩
    by_contra! hh
    exact hr.ne (tendsto_nhds_unique (tendsto_zero_iff_norm_tendsto_zero.mp ht) (hout hh hX))
  · intro h
    exact basin_of_positive _ _ (fun _ hs h' =>
      only_zero e p hr hz hs (by nlinarith [norm_nonneg z]))

theorem unique_circle {z y : ℂ} (hz : z ≠ 0) (hy : y ≠ 0)
    (ha : Cross.Returns (-radial p.w e) z) (hb : Cross.Returns (-radial p.w e) y) :
    ‖z‖ = ‖y‖ := by
  obtain ⟨n,hn,h₁⟩ := (returns p.w e hz).mp ha
  obtain ⟨m,hm,h₂⟩ := (returns p.w e hy).mp hb
  have he : n = m := p.unique e h₁ h₂
  subst m
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp (hn.trans hm.symm)

end Plane.Interpolation.Uniform
