import Plane.GlobeFlow
import Plane.SphereFlow

/-! # Dynamics on the sphere with a flat north pole -/
noncomputable section
namespace Plane.Escape.Globe
open Evolution Filter Topology

/-- The south chart covers all but the north pole. Removing its origin
leaves exactly the regular points. -/
def AllRegular (X : ℂ → ℂ) : Prop :=
  ∀ x, x ≠ 0 → ∀ γ, ODE.Solves X x γ → Tendsto γ atTop (𝓝 0)

variable {X : ℂ → ℂ} {f b g a : Evolution ℂ} {H : Formula} {M e : ℕ}

private theorem complete (hr : f.Reverses b) (hf : f.ForwardComplete)
    (hb : b.ForwardComplete) (hs : f.Solves X) (z : ℂ) :
    ∃ γ, γ 0 = z ∧ IsIntegralCurve γ (fun _ => X) :=
  ⟨Transverse.splice b f z,by simp [Transverse.splice,f.start],
    Transverse.Pole.velocity hr.symm hf hb hs⟩

private theorem periodic (hr : ODE.Realizes f X) (ha : f.Acyclic)
    (γ : ℝ → ℂ) (T : ℝ) (hT : 0 < T) (hp : Function.Periodic γ T)
    (hd : IsIntegralCurve γ (fun _ => X)) (t : ℝ) : γ t = 0 := by
  have hs : ODE.Solves X (γ t) (fun s => γ (t+s)) := by
    refine ⟨by simp,fun s _ => ?_⟩
    have hh := (hd (t+s)).scomp s ((hasDerivAt_id' s).const_add t)
    simpa [Function.comp_def] using (hh.hasDerivWithinAt (s := Set.Ici (0:ℝ)))
  obtain ⟨hl,he⟩ := hr.maximal _ _ hs _ hT.le
  exact by_contra fun h => ha _ h ⟨T,hT,hl,he.trans (hp t)⟩

private theorem iff_attracted (hr : ODE.Realizes f X) (hf : f.ForwardComplete) :
    AllRegular X ↔ ∀ x, x ≠ 0 → f.Attracted x := by
  refine ⟨fun h x hx => ⟨hf x,h x hx _ (hr.solve x (hf x))⟩,?_⟩
  intro h x hx γ hγ
  exact (h x hx).2.congr' ((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
    (hr.maximal x γ hγ t ht).2)

theorem north_eq (H : Formula) (M e : ℕ) :
    invField (-south H M e) = north H M e := by
  funext z
  simp only [north,south,inverted,invField,Pi.neg_apply,inner_neg_right]
  module

namespace Charts
variable (c : Charts (south H M e) (north H M e) f b g a)
include c

theorem both_acyclic (h : EscapeFamily H M) : f.Acyclic ∧ g.Acyclic :=
  c.acyclic (reverse_escape coords brakeSpeed h brake_pos c.south_backward c.backward.backward)

theorem sink (h : EscapeFamily H M) : f.LAS := by
  have hf := c.backward.original
  have hs := c.south_forward
  refine ⟨original_stable coords brakeSpeed h brake_continuous brake_pos hs hf,
    1/2,by norm_num,fun x hx => ⟨hf x,?_⟩⟩
  obtain ⟨γ,τ,hγ,hr,hτ⟩ :=
    Escape.trace coords brakeSpeed h brake_continuous brake_pos hs hf x
  obtain ⟨η,hη,ht⟩ := h.strip e (coords x) ((Complex.abs_re_le_norm x).trans hx.le)
  have hi : Tendsto γ atTop (𝓝 0) := ht.congr' ((eventually_ge_atTop (0:ℝ)).mono
    fun _ h0 => hη.unique hγ (locallyLipschitz h.score M e) h0)
  have hu := (coords.symm.continuous.tendsto 0).comp (hi.comp hτ)
  rw [map_zero] at hu
  refine hu.congr' ((eventually_ge_atTop (0:ℝ)).mono fun t ht => ?_)
  simp only [Function.comp_apply,← (hr t ht).2,coords.symm_apply_apply]

theorem all_iff_total (h : EscapeFamily H M) : AllRegular (south H M e) ↔ Index.Total e := by
  rw [iff_attracted c.realizes_south c.backward.original,
    ← original_iff coords brakeSpeed h brake_continuous brake_pos c.south_forward
      c.backward.original]
  refine ⟨fun hr => ⟨(c.sink h).1,fun x => ?_⟩,fun hg x _ => hg.2 x⟩
  by_cases hx : x = 0
  · subst x
    obtain ⟨δ,hδ,ht⟩ := (c.sink h).2
    exact ht _ (by simpa)
  exact hr x hx

theorem north_iff : AllRegular (south H M e) ↔ ∀ x, x ≠ 0 → g.Escapes x := by
  rw [iff_attracted c.realizes_south c.backward.original]
  constructor
  · intro hs x hx
    have hn := invPoint_zero_iff.not.mpr hx
    simpa using (c.tends_iff hn).mp (hs _ hn)
  exact fun hg x hx => (c.tends_iff hx).mpr (hg _ (invPoint_zero_iff.not.mpr hx))

theorem sphere (h : EscapeFamily H M) : Sphere.Charts (south H M e) := by
  refine ⟨(south_smooth h e).of_le (by simp),?_,south_zero h e,
    complete c.backward.reverse c.backward.original c.backward.backward c.south_forward,
    periodic c.realizes_south (c.both_acyclic h).1⟩
  rw [north_eq]
  exact (north_regular h e).1.of_le (by simp)

theorem north_complete (z : ℂ) :
    ∃ γ, γ 0 = z ∧ IsIntegralCurve γ (fun _ => north H M e) :=
  complete c.reverse c.forward.inverted c.backward.inverted c.north_forward z

theorem north_periodic (h : EscapeFamily H M) (γ : ℝ → ℂ) (T : ℝ) (hT : 0 < T)
    (hp : Function.Periodic γ T) (hd : IsIntegralCurve γ (fun _ => north H M e)) :
    ∀ t, γ t = 0 :=
  periodic c.realizes_north (c.both_acyclic h).2 γ T hT hp hd

end Charts
end Plane.Escape.Globe
