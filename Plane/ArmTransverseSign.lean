import Plane.ArmTransverseFactor
import Plane.SectorLimitTest

/-! # Outward motion near an analytic equilibrium arm -/

noncomputable section
namespace Plane.Sector
open Filter Topology

variable {X : ℂ → ℂ} {γ : ℝ → ℂ} {v : ℂ} {s : ℝ} {k : ℕ}

/-- An odd transverse order gives outward points on one of the two sides.
For even order the leading radial component determines both sides. -/
theorem transverse_outward (ha : AnalyticAt ℝ γ s) (hx : AnalyticAt ℝ X (γ s))
    (hv : normalCLM (deriv γ s) v ≠ 0)
    (hl : ∀ᶠ t in 𝓝 s, ∀ j < k, diff X v j (γ t) = 0)
    (hr : inner ℝ (γ s) (diff X v k (γ s)) ≠ 0) :
    γ s ∈ closure (Outward X) ↔ Odd k ∨ 0 < inner ℝ (γ s) (diff X v k (γ s)) := by
  obtain ⟨u,U,_,hU,he,hd,hu⟩ := transverse_factor ha hx hv hl
  have hf : 0 < (k.factorial:ℝ) := by positivity
  rw [hd,real_inner_smul_right] at hr ⊢
  rw [mul_pos_iff_of_pos_left hf]
  let p := fun y => inner ℝ y (U y)
  have hp : ContinuousAt p (γ s) := continuousAt_id.inner hU.continuousAt
  have hn : p (γ s) ≠ 0 := right_ne_zero_of_mul hr
  let line := fun t : ℝ => γ s + t • v
  have ht : Tendsto line (𝓝 (0:ℝ)) (𝓝 (γ s)) := by
    have hc : ContinuousAt line 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    simpa only [line,zero_smul,add_zero] using hc.tendsto
  have hline : ∀ᶠ t in 𝓝 (0:ℝ), inner ℝ (line t) (X (line t)) = t^k * p (line t) := by
    filter_upwards [hu,ht.eventually he] with t hu' he'
    change u (line t) = t at hu'
    rw [he',hu',real_inner_smul_right]
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have hg : ∀ᶠ y in 𝓝 (γ s), p y < 0 := hp.eventually (gt_mem_nhds hneg)
    constructor
    · intro h
      left
      by_contra hne
      obtain ⟨y,hy,h₁,h₂⟩ :=
        ((mem_closure_iff_frequently.mp h).and_eventually (he.and hg)).exists
      change 0 < inner ℝ y (X y) at hy
      rw [h₁,real_inner_smul_right] at hy
      exact hy.not_ge (mul_nonpos_of_nonneg_of_nonpos
        ((Nat.not_odd_iff_even.mp hne).pow_nonneg _) h₂.le)
    intro h
    have ho := h.resolve_right hneg.not_gt
    apply mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0)))
    filter_upwards [eventually_mem_nhdsWithin, hline.filter_mono nhdsWithin_le_nhds,
      (ht.eventually hg).filter_mono nhdsWithin_le_nhds] with t ht' he' hp'
    change 0 < inner ℝ (line t) (X (line t))
    rw [he']
    exact mul_pos_of_neg_of_neg (ho.pow_neg (Set.mem_Iio.mp ht')) hp'
  · have hg : ∀ᶠ y in 𝓝 (γ s), 0 < p y := hp.eventually (lt_mem_nhds hpos)
    refine ⟨fun _ => .inr hpos, fun _ => ?_⟩
    apply mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    filter_upwards [eventually_mem_nhdsWithin, hline.filter_mono nhdsWithin_le_nhds,
      (ht.eventually hg).filter_mono nhdsWithin_le_nhds] with t ht' he' hp'
    change 0 < inner ℝ (line t) (X (line t))
    rw [he']
    exact mul_pos (pow_pos (Set.mem_Ioi.mp ht') _) hp'

end Plane.Sector
