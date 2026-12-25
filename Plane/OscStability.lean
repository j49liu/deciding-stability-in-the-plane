import Plane.OscEnergy

/-! # Stability and the invariant part of the zero-dissipation set -/

open Filter Topology Set Metric
open Plane.Evolution

namespace Plane.Oscillator

variable {f : Evolution ℂ} {a : ℝ → ℝ}

def Coercive (a : ℝ → ℝ) := ∀ B : ℝ, ∃ R : ℝ, ∀ x, R ≤ |x| → B < potential a x

namespace Model

theorem stable (h : Model f a) (ha : Restoring a) : f.LS := by
  intro ε hε
  obtain ⟨m,hm,hmin⟩ := (isCompact_sphere (0:ℂ) ε).exists_forall_le'
    ha.energy_continuous.continuousOn (a := 0) (fun z hz => ha.energy_pos
      (norm_pos_iff.mp (hε.trans_eq (mem_sphere_zero_iff_norm.mp hz).symm)))
  have hn : ∀ᶠ z in 𝓝 (0:ℂ), energy a z < m := by
    exact ha.energy_continuous.continuousAt.eventually
      (gt_mem_nhds (by simpa using hm : energy a 0 < m))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min ε δ,lt_min hε hδ,fun x hx t ht => ⟨h.complete _ _ ht,?_⟩⟩
  obtain ⟨hxε,hxδ⟩ := lt_min_iff.mp hx
  have he : energy a x < m := hsub (mem_ball_zero_iff.mpr hxδ)
  by_contra! hn
  obtain ⟨s,hs,hs',_⟩ := first_exit hxε ht (h.complete _ _ ht) hn
  exact (not_le_of_gt ((h.bound ha x hs.1).trans_lt he))
    (hmin _ (mem_sphere_zero_iff_norm.mpr hs'))

/-- Every point of the limit set has the same energy. -/
theorem energy_constant (h : Model f a) (ha : Restoring a)
    {x y : ℂ} (hy : MapClusterPt y atTop (f.run x))
    {t : ℝ} (ht : 0 ≤ t) : energy a (f.run y t) = energy a y := by
  refine le_antisymm (h.bound ha y ht) ?_
  have hlow (s : ℝ) (hs : 0 ≤ s) : energy a y ≤ energy a (f.run x s) := by
    have hc : IsClosed {w | energy a w ≤ energy a (f.run x s)} :=
      isClosed_le ha.energy_continuous continuous_const
    exact hc.mem_of_mapClusterPt hy ((eventually_ge_atTop s).mono
      fun _ hu => h.antitone ha x hs (hs.trans hu) hu)
  have hc : IsClosed {w | energy a y ≤ energy a w} :=
    isClosed_le continuous_const ha.energy_continuous
  exact hc.mem_of_mapClusterPt (h.complete.cluster_forward hy ht)
    ((eventually_ge_atTop (0:ℝ)).mono hlow)

theorem cluster_zero (h : Model f a) (ha : Restoring a)
    {x y : ℂ} (hy : MapClusterPt y atTop (f.run x)) : y = 0 := by
  have hvel (t : ℝ) (ht : 0 < t) : (f.run y t).im = 0 := by
    have hd := energy_deriv ha (h.position y t ht.le) (h.velocity y t ht.le)
    have hc : HasDerivAt (fun s => energy a (f.run y s)) 0 t :=
      (hasDerivAt_const t (energy a y)).congr_of_eventuallyEq
        ((lt_mem_nhds ht).mono fun _ hs => h.energy_constant ha hy hs.le)
    have he := hd.unique hc
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left
      (neg_ne_zero.mpr (damping_pos _).ne'))
  have hd : HasDerivAt (fun s => (f.run y s).im) 0 1 :=
    (hasDerivAt_const (1:ℝ) 0).congr_of_eventuallyEq
      ((lt_mem_nhds zero_lt_one).mono hvel)
  have ha0 := (h.velocity y 1 zero_le_one).unique hd
  simp only [acceleration,hvel 1 zero_lt_one,mul_zero,zero_sub,neg_eq_zero] at ha0
  have hx : (f.run y 1).re = 0 := by
    by_contra hne
    have hh := ha.strict _ hne
    simp [ha0] at hh
  have hzero : f.run y 1 = 0 := Complex.ext hx (hvel 1 zero_lt_one)
  by_contra hn
  have he := h.energy_constant ha hy zero_le_one
  rw [hzero,energy_zero] at he
  exact (ha.energy_pos hn).ne he

/-- This convergence argument does not use Poincaré–Bendixson. -/
theorem bounded_attracted (h : Model f a) (ha : Restoring a)
    {x : ℂ} {R : ℝ} (ht : f.Trapped x R) : f.Attracted x := by
  rcases h.complete.pole_or_cluster x with h' | ⟨y,hy,hy'⟩
  · exact h'.resolve_right ht.no_escape
  · exact (hy (h.cluster_zero ha hy')).elim

theorem acyclic (h : Model f a) (ha : Restoring a) : f.Acyclic :=
  fun _ hz hp => hz (h.cluster_zero ha hp.cluster)

theorem gas_of_coercive (h : Model f a) (ha : Restoring a) (hp : Coercive a) :
    f.GAS := by
  refine ⟨h.stable ha,fun x => ?_⟩
  obtain ⟨R,hR⟩ := hp (energy a x)
  apply h.bounded_attracted ha (R := R + Real.sqrt (2 * energy a x))
  intro t ht
  refine ⟨h.complete _ _ ht,?_⟩
  have he := h.bound ha x ht
  let z := f.run x t
  change potential a z.re + z.im^2 / 2 ≤ energy a x at he
  have hx : |z.re| ≤ R := by
    by_contra! hlt
    nlinarith [hR z.re hlt.le,sq_nonneg z.im]
  have hy : |z.im| ≤ Real.sqrt (2 * energy a x) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith [ha.potential_nonneg z.re]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hx hy)

end Model
end Plane.Oscillator
