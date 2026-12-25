import Plane.OscStability

/-! # Escape when the positive potential is bounded -/

open Filter Topology Set Metric
open Plane.Evolution

namespace Plane.Oscillator

variable {f : Evolution ℂ} {a : ℝ → ℝ}

/-- A primitive of an eventually exponentially bounded continuous
function is bounded above on the positive half-line. -/
theorem primitive_upper (hc : Continuous a) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ x in atTop, a x ≤ C * Real.exp (-x)) :
    ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → potential a x ≤ M := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (0:ℝ)))
  let g (x : ℝ) := potential a x + C * Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt g (a x + C * (Real.exp (-x) * -1)) x :=
    (potential_deriv hc x).add (((hasDerivAt_id' x).neg.exp).const_mul C)
  have hanti : AntitoneOn g (Ici R) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (f' := fun x => a x + C * (Real.exp (-x) * -1))
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => by linarith [(hR x (interior_subset hx)).1])
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := R)).bddAbove_image
    (potential_continuous hc).continuousOn
  refine ⟨max B (g R),fun x hx => ?_⟩
  rcases le_total x R with hle | hle
  · exact (hB ⟨x,⟨hx,hle⟩,rfl⟩).trans (le_max_left _ _)
  · have bound : g x ≤ g R := hanti (by simp) hle hle
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ C * Real.exp (-x))).trans
      (bound.trans (le_max_right _ _))

theorem damping_upper : ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → potential damping x ≤ M := by
  apply primitive_upper damping_continuous zero_le_one
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  rw [one_mul,damping]
  exact Real.exp_le_exp.mpr (by nlinarith)

noncomputable def work (a : ℝ → ℝ) (z : ℂ) :=
  z.im + potential a z.re + potential damping z.re

theorem Model.work_deriv (h : Model f a) (ha : Restoring a) (z : ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => work a (f.run z s))
      (((f.run z t).im - 1) * a (f.run z t).re) t := by
  have dx := h.position z t ht
  have hd := ((h.velocity z t ht).add ((potential_deriv ha.continuous _).comp t dx)).add
    ((potential_deriv damping_continuous _).comp t dx)
  convert hd using 1
  · rfl
  · unfold acceleration
    ring

/-- The lower bound on velocity controls position and the sum of
velocity, potential, and accumulated damping. -/
theorem Model.work_estimate (h : Model f a) (ha : Restoring a)
    {z : ℂ} (hz : z.re = 0) {T : ℝ} (hT : 0 ≤ T)
    (hv : ∀ t ∈ Icc (0:ℝ) T, 1 ≤ (f.run z t).im) :
    T ≤ (f.run z T).re ∧ z.im ≤ work a (f.run z T) := by
  have dx (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :=
    (h.position z t ht.1).sub (hasDerivAt_id' t)
  have hmono : MonotoneOn (fun t => (f.run z t).re - t) (Icc (0:ℝ) T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (dx t ht).continuousAt.continuousWithinAt)
      (f' := fun t => (f.run z t).im - 1)
      (fun t ht => (dx t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonneg.mpr (hv _ (interior_subset ht)))
  have hx (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : t ≤ (f.run z t).re := by
    have hh := hmono (left_mem_Icc.mpr hT) ht ht.1
    simpa [f.start,hz,sub_nonneg] using hh
  have hwork : MonotoneOn (fun t => work a (f.run z t)) (Icc (0:ℝ) T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (h.work_deriv ha z ht.1).continuousAt.continuousWithinAt)
      (f' := fun t => ((f.run z t).im - 1) * a (f.run z t).re)
      (fun _ ht => (h.work_deriv ha z (interior_subset ht).1).hasDerivWithinAt)
      (fun t ht => mul_nonneg (sub_nonneg.mpr (hv t (interior_subset ht)))
        (ha.nonneg ((interior_subset ht).1.trans (hx t (interior_subset ht)))))
  refine ⟨hx T (right_mem_Icc.mpr hT),?_⟩
  simpa [f.start,work,hz] using hwork (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT

theorem Model.escape (h : Model f a) (ha : Restoring a)
    (hu : ∃ U : ℝ, ∀ x : ℝ, 0 ≤ x → potential a x ≤ U) :
    ∃ z, z ≠ 0 ∧ f.Escapes z := by
  obtain ⟨U,hU⟩ := hu
  obtain ⟨M,hM⟩ := damping_upper
  have hu0 := hU 0 le_rfl
  have hm0 := hM 0 le_rfl
  rw [potential_zero] at hu0 hm0
  let z : ℂ := ⟨0,2+U+M⟩
  have hz : z.re = 0 := rfl
  have hy : z.im = 2+U+M := rfl
  have hy' : 1 < (f.run z 0).im := by rw [f.start,hy]; linarith
  have hfast (T : ℝ) (hT : 0 ≤ T) : 1 < (f.run z T).im := by
    by_contra! hn
    let K := Icc (0:ℝ) T ∩ (fun t => (f.run z t).im) ⁻¹' {(1:ℝ)}
    have hc := Complex.continuous_im.comp_continuousOn (continuous_run (h.complete z T hT))
    have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' hT hc (show (1:ℝ) ∈ _ from ⟨hn,hy'.le⟩)
    obtain ⟨r,hr,hmin⟩ := hk.exists_isLeast ⟨s,hs,hs'⟩
    have heq : (f.run z r).im = 1 := hr.2
    have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) r) : 1 ≤ (f.run z t).im := by
      by_contra! hlt
      obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' ht.1
        (hc.mono (Icc_subset_Icc_right (ht.2.trans hr.1.2)))
        (show (1:ℝ) ∈ _ from ⟨hlt.le,hy'.le⟩)
      have hru := hmin (show u ∈ K from ⟨⟨hu.1,(hu.2.trans ht.2).trans hr.1.2⟩,hu'⟩)
      have hrt := le_antisymm (hru.trans hu.2) ht.2
      exact hlt.ne (hrt ▸ heq)
    obtain ⟨hx,hw⟩ := h.work_estimate ha hz hr.1.1 hv
    have hx' := hr.1.1.trans hx
    rw [hy,work,heq] at hw
    linarith [hU _ hx', hM _ hx']
  have hz0 : z ≠ 0 := by
    intro hn
    rw [hn,Complex.zero_im] at hy
    linarith
  refine ⟨z,hz0,h.complete _,Filter.tendsto_atTop.mpr fun R => ?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop (0:ℝ)] with t ht ht0
  have hx := (h.work_estimate ha hz ht0 (fun _ hs => (hfast _ hs.1).le)).1
  exact ht.trans (hx.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))

theorem Model.not_gas_of_bounded_potential (h : Model f a) (ha : Restoring a)
    (hu : ∃ U : ℝ, ∀ x : ℝ, 0 ≤ x → potential a x ≤ U) : ¬ f.GAS := by
  intro hg
  obtain ⟨z,_,he⟩ := h.escape ha hu
  obtain ⟨_,ht,ht'⟩ := ((he.large 1).and ((hg.2 z).small zero_lt_one)).exists
  exact not_lt_of_ge ht.le ht'

end Plane.Oscillator
