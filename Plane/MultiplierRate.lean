import Plane.CycleCertificate
import Plane.JointVariation

/-! # Squared-radius displacement over a return time

Factoring the radial velocity by the distance in squared radius gives
a scalar linear equation along every nearby orbit. The mean value
theorem evaluates its integrated coefficient at an intermediate point
of that orbit. This also works when the return time varies.
-/
noncomputable section
namespace Plane.Multiplier
open Real Filter Set Topology Evolution Joint

theorem linear_arc {u g : ℝ → ℝ} {T : ℝ} (ht : 0 < T)
    (hc : ContinuousOn g (Icc 0 T))
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (g t * u t) t) :
    ∃ t ∈ Ioo 0 T, u T = exp (g t * T) * u 0 := by
  let v (s : ℝ) := g (max 0 (min T s))
  have hv : Continuous v := hc.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    (fun _ => ⟨le_max_left ..,max_le ht.le (min_le_left ..)⟩)
  let p (s : ℝ) := ∫ t in (0:ℝ)..s, v t
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt p (g s) s := by
    have he : v s = g s := by simp [v,min_eq_right hs.2,max_eq_right hs.1]
    rw [← he]
    exact (hv.integral_hasStrictDerivAt 0 s).hasDerivAt
  have h₀ : p 0 = 0 := by simp [p]
  obtain ⟨t,ht',he⟩ := exists_hasDerivAt_eq_slope p g ht
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  rw [h₀,sub_zero,sub_zero,eq_div_iff ht.ne'] at he
  let w (s : ℝ) := u s * exp (-p s)
  have hw (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt w 0 s := by
    convert! (hu s hs).fun_mul (hd s hs).neg.exp using 1
    ring
  have hh := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun s hs => (hw s hs).differentiableAt) (fun s hs => by simp [(hw s hs).deriv])
    (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
  have he' : w T = w 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hh))
  simp only [w,h₀,exp_zero,div_one,exp_neg,← div_eq_mul_inv,
    div_eq_iff (exp_pos _).ne'] at he'
  exact ⟨t,ht',by rw [he,he',mul_comm]⟩

variable {F : ℂ → ℂ} {x : ℂ} {f : Evolution ℂ} {d : ℝ}

/-- The quotient is required only in a neighborhood of the circle. -/
def Factor (F : ℂ → ℂ) (x : ℂ) (d : ℝ) :=
  ∃ g : ℂ → ℝ, ∀ y : ℂ, ‖y‖ = ‖x‖ → g y = d ∧
    ∀ᶠ z in 𝓝 y, ContinuousAt g z ∧ squareRate F z = g z * (‖z‖^2 - ‖x‖^2)

private theorem near_run {B : ℝ} {Q : ℂ → Prop} (hl : ∀ t ≥ 0, f.live x t)
    (hQ : ∀ t ≥ 0, ∀ᶠ z in 𝓝 (f.run x t), Q z) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 B, f.live y t ∧ Q (f.run y t) := by
  let U := {p : ℂ × ℝ | f.live p.1 p.2 ∧ Q (f.run p.1 p.2)}
  have hs : ({x} : Set ℂ) ×ˢ Icc 0 B ⊆ interior U := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    obtain rfl : y = x := hy
    have hd := f.domain.mem_nhds (show (y,t) ∈ {p : ℂ × ℝ | f.live p.1 p.2} from hl t ht.1)
    exact mem_interior_iff_mem_nhds.mpr
      (inter_mem hd ((f.continuous.continuousAt hd).tendsto.eventually (hQ _ ht.1)))
  obtain ⟨S,V,hS,_,hs,hv,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior hs
  filter_upwards [hS.mem_nhds (hs (mem_singleton x))] with y hy t ht
  exact (show (y,t) ∈ U from interior_subset (h (show (y,t) ∈ S ×ˢ V from ⟨hy,hv ht⟩)))

/-- Exact displacement formula and limit for any continuous choice of
positive observation time along a transverse line. -/
theorem Factor.displacement (h : Factor F x d) (hd : f.Solves F)
    (hl : ∀ t ≥ 0, f.live x t) (ho : ∀ t ≥ 0, ‖f.run x t‖ = ‖x‖)
    {y : ℝ → ℂ} (hy : Tendsto y (𝓝 0) (𝓝 x))
    {T : ℝ} {τ : ℝ → ℝ} (ht : 0 < T) (hτ : Tendsto τ (𝓝 0) (𝓝 T)) :
    ∃ μ : ℝ → ℝ, Tendsto μ (𝓝 0) (𝓝 (exp (d*T))) ∧
      ∀ᶠ r in 𝓝 (0:ℝ), ‖f.run (y r) (τ r)‖^2 - ‖x‖^2 = μ r * (‖y r‖^2 - ‖x‖^2) := by
  obtain ⟨g,hg⟩ := h
  let B := T + 1
  have hb : T < B := lt_add_one _
  let Q (z : ℂ) := ContinuousAt g z ∧ squareRate F z = g z * (‖z‖^2 - ‖x‖^2)
  have he := near_run (B := B) (Q := Q) hl (fun t ht => (hg _ (ho t ht)).2)
  have hu : ∀ᶠ r in 𝓝 (0:ℝ), ∃ s ∈ Icc 0 B, ‖f.run (y r) (τ r)‖^2 - ‖x‖^2 =
      exp (g (f.run (y r) s) * τ r) * (‖y r‖^2 - ‖x‖^2) := by
    filter_upwards [hy.eventually he,hτ.eventually (Ioo_mem_nhds ht hb)] with r hr htr
    have hsub : Icc 0 (τ r) ⊆ Icc 0 B := Icc_subset_Icc_right htr.2.le
    have hs (u : ℝ) (hu : u ∈ Icc 0 (τ r)) :=
      hd (y r) u hu.1 (hr u (hsub hu)).1
    have hc : ContinuousOn (fun u => g (f.run (y r) u)) (Icc 0 (τ r)) :=
      fun u hu => ((hr u (hsub hu)).2.1.comp (hs u hu).continuousAt).continuousWithinAt
    have hv (u : ℝ) (hu : u ∈ Icc 0 (τ r)) :
        HasDerivAt (fun t => ‖f.run (y r) t‖^2 - ‖x‖^2)
          (g (f.run (y r) u) * (‖f.run (y r) u‖^2 - ‖x‖^2)) u := by
      rw [← (hr u (hsub hu)).2.2]
      exact (squareRate_deriv (hs u hu)).sub_const _
    obtain ⟨s,hs',h'⟩ := linear_arc htr.1 hc hv
    exact ⟨s,hsub (Ioo_subset_Icc_self hs'),by simpa only [f.start] using h'⟩
  choose! s hs using fun r (hr : ∃ s ∈ Icc 0 B, ‖f.run (y r) (τ r)‖^2 - ‖x‖^2 =
      exp (g (f.run (y r) s) * τ r) * (‖y r‖^2 - ‖x‖^2)) => hr
  have hlim : Tendsto (fun r => g (f.run (y r) (s r))) (𝓝 0) (𝓝 d) := by
    apply tendsto_def.mpr
    intro U hU
    have hw (t : ℝ) (ht : 0 ≤ t) : ∀ᶠ z in 𝓝 (f.run x t), g z ∈ U := by
      obtain ⟨he',hc⟩ := hg _ (ho t ht)
      exact hc.self_of_nhds.1.tendsto.eventually (by rwa [he'])
    filter_upwards [hu,hy.eventually (near_run (Q := fun z => g z ∈ U) (B := B) hl hw)]
      with r hr hr'
    exact (hr' _ (hs _ hr).1).2
  refine ⟨_,(hlim.mul hτ).rexp,?_⟩
  filter_upwards [hu] with r hr using (hs r hr).2

end Plane.Multiplier
