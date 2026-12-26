import Plane.CircuitCornerMap

/-! # Division by the nonzero logarithmic rate in a corner -/

noncomputable section
namespace Plane.Foliate.Circuit
open Filter Topology BlowupLift

variable {α : Type*} {C : Labels α} {L : ℂ → ℝ}
  {V : ℂ → ℂ} {p q : ℂ → ℝ}

/-- The two rates have opposite signs on the incident positive half-axes. -/
def Opposite (p q : ℂ → ℝ) :=
  ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), p t * q ⟨0,t⟩ < 0

theorem Opposite.interchange (h : Opposite p q) :
    Opposite (q ∘ orient true) (p ∘ orient true) := by
  filter_upwards [h] with t ht
  change q ⟨0,t⟩ * p t < 0
  rwa [mul_comm]

private theorem along_horizontal (hp : AnalyticAt ℝ p 0) :
    Tendsto (fun x : ℝ => p x) (𝓝[>] 0) (𝓝 (p 0)) := by
  have ht : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  exact hp.continuousAt.tendsto.comp ht

theorem Opposite.ratio (h : Opposite p q) (hq : AnalyticAt ℝ q 0) (hn : q 0 ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < -p t / q t := by
  have hv : Tendsto (fun x : ℝ => q ⟨0,x⟩) (𝓝[>] 0) (𝓝 (q 0)) :=
    (Hyper.vertical_analytic hq).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [h,(hv.mul (along_horizontal hq)).eventually (lt_mem_nhds (mul_self_pos.mpr hn))]
    with t ht hu
  rcases mul_pos_iff.mp hu with ⟨hs,hq'⟩|⟨hs,hq'⟩
  · exact div_pos (neg_pos.mpr (lt_of_not_ge fun h => ht.not_ge (mul_nonneg h hs.le))) hq'
  have hp : 0 < p t := lt_of_not_ge fun h => ht.not_ge (mul_nonneg_of_nonpos_of_nonpos h hs.le)
  exact div_pos_of_neg_of_neg (neg_neg_of_pos hp) hq'

/-- Once the y-rate is normalized to −1, a vanishing x-rate gives
the weak case. A positive x-rate allows a second change of clock. -/
private theorem normalized (hh : HyperLaw C) (hw : WeakLaw C)
    (hp : AnalyticAt ℝ p 0) (hs : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < p t)
    (ht : Tracks (fun z => Complex.mk (z.re*p z) (-z.im)) quadrant L) :
    Across C L true false false := by
  by_cases hz : p 0 = 0
  · exact hw (f := p ∘ Complex.equivRealProdCLM.symm)
      (hp.comp_of_eq (Complex.equivRealProdCLM.symm.analyticAt _) rfl) hz hs ht
  have hn : 0 < p 0 := lt_of_le_of_ne
    (ge_of_tendsto (along_horizontal hp) (hs.mono fun _ ht => ht.le)) (Ne.symm hz)
  apply hh (a := fun z => (p z)⁻¹) (hp.inv hz) (inv_pos.mpr hn)
  apply ht.parallel
  filter_upwards [hp.continuousAt.eventually_ne hz] with w hw'
  refine ⟨(p w)⁻¹,Complex.ext ?_ ?_⟩
  · rw [Complex.smul_re]
    change w.re = (p w)⁻¹ * (w.re * p w)
    field_simp
  rw [Complex.smul_im]
  change -(p w)⁻¹ * w.im = (p w)⁻¹ * -w.im
  ring

private theorem strong_second (hh : HyperLaw C) (hw : WeakLaw C)
    (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0) (hn : q 0 ≠ 0) (hs : Opposite p q)
    (hf : ∀ᶠ w in 𝓝 (0:ℂ), (V w).re = w.re * p w ∧ (V w).im = w.im * q w)
    (ht : Tracks V quadrant L) : Across C L true false false := by
  apply normalized hh hw (p := fun w => -p w / q w) (hp.neg.div hq hn) (hs.ratio hq hn)
  apply ht.parallel
  filter_upwards [hf,hq.continuousAt.eventually_ne hn] with w hv hn'
  refine ⟨-(q w)⁻¹,Complex.ext ?_ ?_⟩
  · rw [Complex.smul_re]
    change w.re * (-p w / q w) = -(q w)⁻¹ * (V w).re
    rw [hv.1]
    ring
  rw [Complex.smul_im]
  change -w.im = -(q w)⁻¹ * (V w).im
  rw [hv.2]
  field_simp

theorem compare_rates (hh : HyperLaw C) (hw : WeakLaw C)
    (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0) (hn : p 0 ≠ 0 ∨ q 0 ≠ 0)
    (hs : Opposite p q)
    (hf : ∀ᶠ w in 𝓝 (0:ℂ), (V w).re = w.re * p w ∧ (V w).im = w.im * q w)
    (ht : Tracks V quadrant L) : Across C L true false false := by
  rcases hn with hn|hn
  · apply Across.interchange
    refine strong_second hh hw (hq.comp_of_eq (analytic_orient true _) rfl)
      (hp.comp_of_eq (analytic_orient true _) rfl) hn hs.interchange ?_ ht.interchange
    have ho : Tendsto (orient true) (𝓝 0) (𝓝 0) := (analytic_orient true 0).continuousAt
    filter_upwards [ho.eventually hf] with w h using ⟨h.2,h.1⟩
  exact strong_second hh hw hp hq hn hs hf ht

end Plane.Foliate.Circuit
