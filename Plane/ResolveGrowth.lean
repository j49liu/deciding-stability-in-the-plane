import Plane.ResolveOrder
import Plane.BlowupAnalyticDivide
import Plane.BlowupAnalyticPull
import Plane.Growth

/-!
# Lower bounds for successive transforms

A monomial lower bound is needed only off both axes. After cancellation,
truncate the new exponent at zero. The only impossible case is a positive
constant lower bound at a zero of the residual pair.
-/
noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries BlowupJet Filter Topology

def Expansion (A : Jet) (F : Pt → Pt) :=
  ∀ᶠ z in 𝓝 (0:Pt), HasSum (term A z) (F z)

def Bound (F : Pt → Pt) (s : Bool) (d e : ℕ) :=
  ∃ l : ℝ, 0 < l ∧ ∀ᶠ z in 𝓝 (0:Pt), z 0 ≠ 0 → z 1 ≠ 0 →
    l * |z (first s)|^d * |z (second s)|^e ≤ ‖F z‖

variable {F G : Pt → Pt} {A : Jet} {d e m : ℕ} {s : Bool} {c : ℝ}

theorem Expansion.analytic (h : Expansion A F) : AnalyticAt ℝ F 0 := by
  obtain ⟨r,C,hr,hm,hs⟩ := near_majorant h
  exact (hm.expansion hr hs).analyticAt

theorem Expansion.center (h : Expansion A F) : F 0 = A (0,0) := by
  have he : HasSum (term A 0) (term A 0 (0,0)) := by
    apply hasSum_single
    rintro ⟨i,j⟩ hn
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun hj => hn (by rw [hi,hj])
      simp [term,zero_pow hj]
    · simp [term,zero_pow hi]
  simpa [term] using h.self_of_nhds.unique he

theorem Expansion.step (h : Expansion A F) (ho : Order A m) (s : Bool) (c : ℝ) :
    ∃ G, Expansion (child A m s c) G ∧
      ∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = (z 0 ^ m) • G z :=
  divide_near (pull_near s c h) ho.low.pull_divisible

theorem Bound.pos (h : Bound F s d e) (hf : ContinuousAt F 0) (hz : F 0 = 0) :
    0 < d + e := by
  obtain ⟨l,hl,hb⟩ := h
  by_contra hn
  have he : ∀ᶠ z in 𝓝 (0:Pt), ‖F z‖ < l :=
    hf.norm.tendsto.eventually (gt_mem_nhds (by simpa [hz]))
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp (hb.and he)
  obtain ⟨t,ht,htr⟩ := exists_between hr
  have hx : dist (![t,t] : Pt) 0 < r := by simpa [norm_point,abs_of_pos ht]
  obtain ⟨hu,hv⟩ := hs hx
  have hw := hu ht.ne' ht.ne'
  simp only [show d = 0 by omega,show e = 0 by omega,pow_zero,mul_one] at hw
  exact (not_lt_of_ge hw) hv

theorem initial {N : ℕ} {l : ℝ} (hl : 0 < l) (hg : Isolates.Lower F N l) (s : Bool) :
    Bound F s N 0 := by
  obtain ⟨r,hr,hs⟩ := hg
  refine ⟨l,hl,Metric.eventually_nhds_iff.mpr ⟨r,hr,?_⟩⟩
  intro z hz hx _
  rw [dist_zero_right] at hz
  rw [pow_zero,mul_one]
  have h₁ := norm_le_pi_norm z (first s)
  rw [Real.norm_eq_abs] at h₁
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h₁ N) hl.le).trans
    (hs z (norm_pos_iff.mpr fun he => hx (congrFun he 0)) hz)

theorem Bound.flip (h : Bound F false d e) : Bound F true e d := by
  obtain ⟨l,hl,hb⟩ := h
  refine ⟨l,hl,?_⟩
  filter_upwards [hb] with z hz hx hy
  rw [mul_right_comm]
  exact hz hx hy

def keep (c : ℝ) (e : ℕ) := if c = 0 then e else 0

private theorem shifted (c : ℝ) (e : ℕ) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ z in 𝓝 (0:Pt), z 1 ≠ 0 →
      z 1+c ≠ 0 ∧ k * |z 1|^(keep c e) ≤ |z 1+c|^e := by
  by_cases hc : c = 0
  · subst c
    exact ⟨1,one_pos,Eventually.of_forall fun z hz => by simp [keep,hz]⟩
  have hp := abs_pos.mpr hc
  have ht : ContinuousAt (fun z : Pt => |z 1+c|) 0 :=
    ((continuous_apply 1).add continuous_const).abs.continuousAt
  refine ⟨(|c|/2)^e,by positivity,?_⟩
  have he : ∀ᶠ z in 𝓝 (0:Pt), |c|/2 < |z 1+c| :=
    ht.tendsto.eventually (lt_mem_nhds (by simpa using half_lt_self hp))
  filter_upwards [he] with z hz _
  refine ⟨abs_pos.mp ((half_pos hp).trans hz),?_⟩
  simpa [keep,hc] using pow_le_pow_left₀ (half_pos hp).le hz.le e

private theorem chart_near (s : Bool) (c : ℝ) : Tendsto (chart s c) (𝓝 0) (𝓝 0) := by
  have he : chart s c 0 = 0 := by funext i; cases s <;> fin_cases i <;> simp [chart]
  have hc : Continuous (chart s c) := by
    apply continuous_pi
    intro i
    cases s <;> fin_cases i <;> simp [chart] <;> fun_prop
  simpa only [he] using hc.continuousAt.tendsto (x := (0:Pt))

theorem Bound.step (h : Bound F s d e)
    (ht : ∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = (z 0 ^ m) • G z) :
    Bound G false (d+e-m) (keep c e) := by
  obtain ⟨l,hl,hb⟩ := h
  obtain ⟨k,hk,hs⟩ := shifted c e
  have hc : ∀ᶠ z in 𝓝 (0:Pt), |z 0| < 1 :=
    (show ContinuousAt (fun z : Pt => |z 0|) 0 from (continuous_apply 0).abs.continuousAt).tendsto.eventually
      (gt_mem_nhds (by simp))
  refine ⟨l*k,mul_pos hl hk,?_⟩
  filter_upwards [ht,(chart_near s c).eventually hb,hs,hc] with z hz hb' hs' hu hx hy
  obtain ⟨hn,hq⟩ := hs' hy
  have hr : l * |z 0|^d * |z 0 * (z 1+c)|^e ≤ ‖F (chart s c z)‖ := by
    cases s
    · exact hb' hx (mul_ne_zero hx hn)
    · exact hb' (mul_ne_zero hx hn) hx
  rw [hz,norm_smul,Real.norm_eq_abs,abs_pow,abs_mul,mul_pow] at hr
  apply le_of_mul_le_mul_left _ (pow_pos (abs_pos.mpr hx) m)
  change |z 0|^m * (l*k*|z 0|^(d+e-m)*|z 1|^keep c e) ≤ _
  calc
    _ = l * |z 0|^(m+(d+e-m)) * (k*|z 1|^keep c e) := by rw [pow_add];ring
    _ ≤ l * |z 0|^(d+e) * |z 1+c|^e := by
      have hp := pow_le_pow_of_le_one (abs_nonneg (z 0)) hu.le
        (show d+e ≤ m+(d+e-m) by omega)
      gcongr
    _ ≤ _ := by rw [pow_add];exact le_trans (le_of_eq (by ring)) hr

end Plane.Resolve
