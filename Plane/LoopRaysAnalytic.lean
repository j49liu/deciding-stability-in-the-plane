import Plane.LoopRaysSign
import Plane.TransverseSection

/-! # The homoclinic direction test for an analytic equilibrium -/
noncomputable section
namespace Plane.Transverse
open Plane.Evolution Filter Set Topology Complex

theorem ray {z w : ℂ} (hz : z ≠ 0) (hw : ‖w‖ = 1) :
    ‖z‖⁻¹ • z = w ↔ (z*w⁻¹).im = 0 ∧ 0 < (z*w⁻¹).re := by
  have hp := norm_pos_iff.mpr hz
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have he : ‖z‖⁻¹ • z = w ↔ z = (‖z‖ : ℂ)*w := by
    rw [inv_smul_eq_iff₀ hp.ne',Complex.real_smul]
  rw [he]
  constructor
  · intro h
    have ht : z*w⁻¹ = (‖z‖:ℂ) :=
      (congrArg (fun u => u*w⁻¹) h).trans (mul_inv_cancel_right₀ hn _)
    rw [ht,Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,hp⟩
  · rintro ⟨him,hre⟩
    have h : (((z*w⁻¹).re):ℂ) = z*w⁻¹ := Complex.ext rfl (by simp [him])
    have h' := congrArg norm h
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hre,norm_mul,norm_inv,hw,inv_one,
      mul_one] at h'
    rw [h'] at h
    rw [h,inv_mul_cancel_right₀ hn]

theorem analytic_ray {G : ℂ → ℂ} {γ : ℝ → ℂ} (ho : OrderLaw) (ha : AnalyticAt ℝ G 0)
    (hi : Function.Injective γ) (hn : ∀ t, γ t ≠ 0)
    (ht : Tendsto γ atTop (𝓝 0)) (hb : Tendsto γ atBot (𝓝 0))
    (hd : ∀ t, HasDerivAt γ (G (γ t)) t) :
    RayTest (fun t => ‖γ t‖⁻¹ • γ t) := by
  intro w hw
  obtain ⟨t,he⟩ := hw.exists
  have hunit : ‖w‖ = 1 := by
    rw [← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn t))]
  have hw' : w ≠ 0 := norm_ne_zero_iff.mp (hunit.trans_ne one_ne_zero)
  let δ (t : ℝ) := γ t * w⁻¹
  let g (z : ℂ) := (G (z*w) * w⁻¹).im
  have hga : AnalyticAt ℝ g 0 := by
    have h₀ : AnalyticAt ℝ (fun z : ℂ => z*w) 0 := analyticAt_id.mul analyticAt_const
    have h₁ : AnalyticAt ℝ G ((0:ℂ)*w) := by simpa using ha
    have h₂ : AnalyticAt ℝ (fun z : ℂ => G (z*w)) 0 := h₁.comp (f := fun z => z*w) h₀
    have h₃ : AnalyticAt ℝ (fun z : ℂ => G (z*w) * w⁻¹) 0 := h₂.mul analyticAt_const
    exact (Complex.imCLM.analyticAt _).comp h₃
  have hδ (s : ℝ) : HasDerivAt δ (G (γ s)*w⁻¹) s := (hd s).mul_const _
  have hdc : Continuous δ := continuous_iff_continuousAt.mpr fun s => (hδ s).continuousAt
  have hdi : Function.Injective δ :=
    fun _ _ h => hi (mul_right_cancel₀ (inv_ne_zero hw') h)
  have hdn (s : ℝ) : δ s ≠ 0 := mul_ne_zero (hn s) (inv_ne_zero hw')
  have hdt : Tendsto δ atTop (𝓝 0) := by simpa [δ] using ht.mul_const w⁻¹
  have hdb : Tendsto δ atBot (𝓝 0) := by simpa [δ] using hb.mul_const w⁻¹
  have hdg (s : ℝ) : HasDerivAt (fun t => (δ t).im) (g (δ s)) s := by
    have he : δ s*w = γ s := by simp [δ,hw']
    unfold g
    rw [he]
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hδ s)
  have hf : ∃ᶠ s in atTop, (δ s).im = 0 ∧ 0 < (δ s).re :=
    hw.mono fun s h => (ray (hn s) hunit).mp h
  exact (axis ho hga hdc hdi hdn hdt hdb hdg hf).mono fun s h => (ray (hn s) hunit).mpr h

variable {G : ℂ → ℂ} {f b : Evolution ℂ}

theorem homoclinic_ray (ho : OrderLaw) (ha : AnalyticAt ℝ G 0)
    (hr : Reverses f b) (hc : b.ForwardComplete) (hg : b.Solves G)
    (x : ℂ) (hx : x ≠ 0) (hf : f.Attracted x) (hb : b.Attracted x) :
    RayTest (b.Directions x) := by
  have hs := analytic_ray ho ha (splice_injective hr hc hx hf hb) (splice_ne hr hx hf hb)
    (splice_top f hb) (splice_bot b hf) (splice_deriv hr hc hf hg)
  intro w hw
  have h := hs w ((hw.and_eventually (eventually_ge_atTop (0:ℝ))).mono fun t ht => by
    simpa only [splice,ite_eq_left ht.2,Directions] using ht.1)
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t ht ht'
  simpa only [splice,ite_eq_left ht',Directions] using ht

theorem ls_iff_no_outgoing (ho : OrderLaw) (ha : AnalyticAt ℝ G 0)
    (hc : Continuous G) (hz : ∀ z, z ≠ 0 → G z ≠ 0)
    (hr : Reverses f b) (hf : f.ForwardComplete) (hb : b.ForwardComplete)
    (hg : b.Solves G) (ht : ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ < δ → f.Attracted x) :
    f.LS ↔ ∀ x, x ≠ 0 → b.Attracted x → ¬ b.HasDirection x :=
  hr.ls_iff_no_outgoing hf hb (ordered ho hc hz hb hf hr.symm hg) ht
    (homoclinic_ray ho ha hr hb hg)

end Plane.Transverse
