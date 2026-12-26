import Plane.AngularDecision
import Plane.CycleCertificate

/-!
# The ray is a genuine transverse first section

At a periodic point on the positive ray, the return map in the coordinate
centered at that point is exactly a translate of the angular return.
-/

noncomputable section
namespace Plane.Angular
open Real Set Filter Topology Euler.Net
open Escape (coords)

variable {f : Evolution ℂ} {F : ℂ → ℂ} {r : ℝ}
    (ha : Spiral.Angular (pointField F)) (hf : f.Solves F)

include ha hf in
theorem ray_turn (hr : 0 < r) (hl : f.live r (2*π)) :
    f.run r (2*π) = (radial f r:ℂ) := by
  have hl' : (pointFlow f).live (Spiral.axis r) (2*π) := by
    rwa [← Spiral.coords_real,pointFlow_live]
  have h := (Spiral.back ha (point_traces hf) hr.le hl').1
  rw [← Spiral.coords_real,pointFlow_run,← Spiral.coords_real] at h
  exact coords.injective h

include ha hf in
theorem first_hit (hr : 0 < r) {t : ℝ} (ht : t ∈ Ioo 0 (2*π)) (hl : f.live r t)
    {s : ℝ} (hs : 0 < s) : f.run r t ≠ (s:ℂ) := by
  intro he
  have hl' : (pointFlow f).live (Spiral.axis r) t := by
    rwa [← Spiral.coords_real,pointFlow_live]
  have h := Spiral.from_ray ha (point_traces hf) hr.le ht.1.le hl'
  rw [← Spiral.coords_real,pointFlow_run,coords.symm_apply_apply,he,Complex.norm_real,
    Real.norm_of_nonneg hs.le,Cutoff.spin] at h
  have hex : Complex.exp (t*Complex.I) = 1 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')
    rw [mul_one,← h]
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hex
  have he' : t = (k:ℝ)*(2*π) := by
    apply Complex.ofReal_injective
    push_cast
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hk]
    ring
  rw [he',mem_Ioo] at ht
  have hp : 0 < k := by exact_mod_cast (pos_of_mul_pos_left ht.1 two_pi_pos.le)
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hp
  exact ht.2.not_ge (le_mul_of_one_le_left two_pi_pos.le h₁)

include ha in
theorem ray_speed (hr : 0 < r) : 0 < Cycle.speed F 1 r := by
  obtain ⟨b,_,hb⟩ := ha.radial
  have he := hb (coords (r:ℂ))
  rw [pointField_coords,coords.symm_apply_apply,coords.symm_apply_apply] at he
  simpa [Cycle.speed,he] using hr

include ha hf in
theorem ray_branch (hr : 0 < r) (hl : f.live r (2*π)) :
    ∃ s : Cycle.Branch f ((r:ℂ),1) (2*π), (∀ u, s.time u = 2*π) ∧
      s.P =ᶠ[𝓝 0] (fun u => radial f (r+u) - r) := by
  have hc : Continuous (fun u : ℝ => (((r+u:ℝ):ℂ),2*π)) := by fun_prop
  have hu : ∀ᶠ u : ℝ in 𝓝 0, 0 < r+u ∧ f.live (r+u:ℝ) (2*π) := by
    have h₀ : ∀ᶠ u : ℝ in 𝓝 0, 0 < r+u :=
      (isOpen_lt continuous_const (continuous_const.add continuous_id)).eventually_mem (by simpa)
    exact h₀.and ((f.domain.preimage hc).eventually_mem (by simpa using hl))
  have hs (u : ℝ) : Cycle.move ((r:ℂ),1) u = ((↑(r+u):ℂ),1) := by simp [Cycle.move]
  have hv : ∀ᶠ u in 𝓝 (0:ℝ), f.live (Cycle.move ((r:ℂ),1) u).1 (2*π) ∧
      Cycle.H f (Cycle.move ((r:ℂ),1) u) (2*π) = 0 := by
    filter_upwards [hu] with u hh
    rw [hs u]
    exact ⟨hh.2,by simp only [Cycle.H,Cycle.effect,ray_turn ha hf hh.1 hh.2,
      map_one,mul_one,Complex.sub_im,Complex.ofReal_im,sub_self]⟩
  let s : Cycle.Branch f ((r:ℂ),1) (2*π) :=
    ⟨fun _ => 2*π,rfl,continuousAt_const,hv⟩
  refine ⟨s,fun _ => rfl,?_⟩
  filter_upwards [hu] with u hh
  simp only [s,Cycle.Branch.P,Cycle.D,Cycle.effect,hs,ray_turn ha hf hh.1 hh.2,
    map_one,mul_one,Complex.sub_re,Complex.ofReal_re,norm_one,one_pow,div_one]
  ring

private theorem translate_hyper {P Q : ℝ → ℝ}
    (h : Q =ᶠ[𝓝 0] (fun u => P (r+u)-r)) :
    Return.Hyperbolic Q 0 ↔ Return.Hyperbolic P r := by
  constructor
  · rintro ⟨d,hd,hq⟩
    have he : P =ᶠ[𝓝 r] (fun x => Q (x-r)+r) := by
      have ht : Tendsto (fun x => x-r) (𝓝 r) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 r)).sub_const r
      filter_upwards [ht.eventually h] with x hx
      rw [hx,add_sub_cancel,sub_add_cancel]
    have hq' : HasDerivAt Q d (r-r) := by simpa
    have hd' := (hq'.comp (h := fun x => x-r) r (show HasDerivAt (fun x => x-r) 1 r by
      exact (hasDerivAt_id' r).sub_const r))
    exact ⟨d,hd,by simpa using (hd'.add_const r).congr_of_eventuallyEq he⟩
  · rintro ⟨d,hd,hp⟩
    have hp' : HasDerivAt P d (r+0) := by simpa
    have hd' := hp'.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add r)
    exact ⟨d,hd,by simpa using (hd'.sub_const r).congr_of_eventuallyEq h⟩

include ha hf in
theorem radial_hyperbolic (hr : 0 < r) (hl : f.live r (2*π)) (he : radial f r = r)
    (hh : Return.Hyperbolic (radial f) r) : Cycle.Hyperbolic f F r := by
  obtain ⟨s,_,hs⟩ := ray_branch ha hf hr hl
  exact ⟨⟨1,_,two_pi_pos,hl,by rw [ray_turn ha hf hr hl,he],ray_speed ha hr,s⟩,
    (translate_hyper hs).mpr hh⟩

/-- Only periodic orbits contained in a sufficiently small disk need the
ray multiplier promise. No disk radius occurs in the enumeration. -/
def SmallSlope (f : Evolution ℂ) :=
  ∃ R > (0:ℝ), ∀ r : ℝ, 0 < r → Cycle.Inside f (Metric.ball 0 R) r →
    Return.Hyperbolic (radial f) r

include ha hf in
theorem SmallSlope.hyper (h : SmallSlope f) : Hyper f := by
  obtain ⟨R,hR,h⟩ := h
  obtain ⟨a,ha',hu⟩ := f.small_for_finite_time (2*π) hR
  refine ⟨a,ha',fun r hr he => h r hr.1 ?_⟩
  have ht := hu (r:ℂ) (by rw [Complex.norm_real,Real.norm_of_nonneg hr.1.le]; exact hr.2)
  have hl := (ht _ (right_mem_Icc.mpr two_pi_pos.le)).1
  have hx : f.run r (2*π) = r := by rw [ray_turn ha hf hr.1 hl]; exact congrArg Complex.ofReal he
  exact ⟨Complex.ofReal_ne_zero.mpr hr.1.ne',⟨_,two_pi_pos,hl,hx⟩,
    Cycle.repeat_inside two_pi_pos hx (fun t hh =>
      ⟨(ht t hh).1,mem_ball_zero_iff.mpr (ht t hh).2⟩)⟩

theorem slope_upper {D : ℕ → Prop} {f b : ℕ → Evolution ℂ} {F : ℕ → ℂ → ℂ}
    (s : Probe.System (fun e _ => D e) f F)
    (ha : ∀ e, D e → Spiral.Angular (pointField (F e)))
    (hr : ∀ e, D e → (f e).Reverses (b e))
    (hh : ∀ e, D e → SmallSlope (f e)) :
    Upper Scalar.PiTwo D (fun e => (f e).LS) ∧ Upper Scalar.SigmaTwo D (fun e => (f e).LAS) := by
  apply local_upper s ha hr
  obtain ⟨_,_,_,hf⟩ := s
  exact fun e he => SmallSlope.hyper (ha e he) (hf e 0 he).2 (hh e he)

end Plane.Angular
