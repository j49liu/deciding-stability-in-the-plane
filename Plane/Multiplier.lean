import Plane.MultiplierCross
import Plane.MultiplierJoint
import Plane.OscMaximal
import Plane.CycleStability

/-! # Hyperbolicity promises for the complete flows in the lower bounds -/
noncomputable section
namespace Plane
open Evolution Plane.Cycle LocalFlow
open scoped ContDiff

namespace Multiplier

theorem model {F : ℂ → ℂ} (hl : LocallyLipschitz F) (hz : F 0 = 0)
    (hc : ∀ x, ∃ γ, ODE.Solves F x γ) :
    ∃ f : Evolution ℂ, ODE.Realizes f F ∧ f.Solves F ∧ f.ForwardComplete := by
  have h := realizes_lip hl hz
  refine ⟨_,h,evolution_solves_lip hl hz,fun x t ht => ?_⟩
  obtain ⟨γ,hγ⟩ := hc x
  exact (h.maximal x γ hγ t ht).1

theorem small {F : ℂ → ℂ} {f : Evolution ℂ}
    (hp : ∀ x, x ≠ 0 → f.Returns x → Hyperbolic f F x) : SmallHyperbolic f F :=
  ⟨1,zero_lt_one,fun x hx => hp x hx.1 hx.2.1⟩

end Multiplier

namespace Cross
open Radial

/-- The derivative of the actual return multiplies the initial value of
every solution of the transverse variational equation. -/
theorem return_variation {A : ℝ → ℝ} {f : Evolution ℂ} {x : ℂ}
    (hs : ContDiff ℝ 1 A) (hb : Bounded A) (ht : Transverse A)
    (hd : f.Solves (field A)) (hx : x ≠ 0) (hp : f.Returns x) :
    let d := deriv (line A) ‖x‖
    ∃ s : ReturnData f (field A) x, s.T = 2 * Real.pi ∧
      0 < deriv s.branch.P 0 ∧ deriv s.branch.P 0 ≠ 1 ∧
      ∀ v : ℝ → ℝ, (∀ t, HasDerivAt v (d * v t) t) →
        v s.T = deriv s.branch.P 0 * v 0 := by
  obtain ⟨hn,s,he,h⟩ := return_derivative hs hb ht hd hx hp
  refine ⟨s,he,by rw [h.deriv]; exact Real.exp_pos _,by rwa [h.deriv],fun v hv => ?_⟩
  rw [Joint.scalar_solution hv,h.deriv,he]

theorem Transverse.realization {A : ℝ → ℝ} (ht : Transverse A)
    (hs : ContDiff ℝ 1 A) (hb : Bounded A) :
    ∃ f : Evolution ℂ, ODE.Realizes f (field A) ∧ f.Solves (field A) ∧ f.ForwardComplete ∧
      ∀ x, x ≠ 0 → f.Returns x → Hyperbolic f (field A) x := by
  have hc (x : ℂ) : ∃ γ, ODE.Solves (field A) x γ := by
    obtain ⟨γ,hx,hγ⟩ := complete hs hb x
    exact ⟨γ,hx,hγ.isIntegralCurveOn _⟩
  obtain ⟨f,h,hd,hf⟩ := Multiplier.model (regular hs).locallyLipschitz (by simp [field]) hc
  exact ⟨f,h,hd,hf,fun _ => ht.hyperbolic hs hb hd⟩

variable {U : ℕ → ℕ → Prop} {H : Height} (h : Classified U H) (e : ℕ)
include h

theorem outside_realization :
    let F := field (outside H e)
    ∃ f : Evolution ℂ, ODE.Realizes f F ∧ f.Solves F ∧ f.ForwardComplete ∧
      (∀ x, ∃ R, ∀ t ≥ 0, ‖f.run x t‖ ≤ R) ∧
      (∀ x, x ≠ 0 → f.Returns x → Hyperbolic f F x) := by
  obtain ⟨f,hr,hd,hf,hp⟩ := (transverse_outside h e).realization
    (outside_smooth h e) (bounded_outside h e)
  exact ⟨f,hr,hd,hf,fun x => outside_bounded_orbits h e (hr.solve x (hf x)),hp⟩

theorem inside_realization {σ : ℝ} (hσ : σ ≠ 0) :
    let F := field (inside H e σ)
    ∃ f : Evolution ℂ, ODE.Realizes f F ∧ f.Solves F ∧ f.ForwardComplete ∧
      SmallHyperbolic f F ∧ ∀ x, x ≠ 0 → f.Returns x → Hyperbolic f F x := by
  obtain ⟨f,hr,hd,hf,hp⟩ := (transverse_inside h e hσ).realization
    (inside_C1 h e σ) (bounded_inside h e σ)
  exact ⟨f,hr,hd,hf,Multiplier.small hp,hp⟩

end Cross

namespace Joint
open Escape Rates Index

/-- The normal component of the variational flow over a full turn
is multiplication by the derivative of the section return. -/
theorem return_variation {U V : ℕ → ℕ → Prop} {H : Formula} {K : ℕ → ℝ → ℝ}
    {i : ℕ} {f : Evolution ℂ} {w : ℂ} (hh : BandScore U H) (hk : Cross.Classified V K)
    (hd : f.Solves (jointField H K i)) (hw : w ≠ 0) (hp : f.Returns w) :
    ∃ r : ReturnData f (jointField H K i) w, r.T = period (‖invPoint w‖^2) ∧
      0 < deriv r.branch.P 0 ∧ deriv r.branch.P 0 ≠ 1 ∧
      (∀ Z, Variational (jointField H K i) (orbit w) Z →
        normal w (Z r.T) = deriv r.branch.P 0 * normal w (Z 0)) ∧
      ∃ Z, Variational (jointField H K i) (orbit w) Z ∧ Z 0 = w ∧
        normal w (Z r.T) ≠ normal w (Z 0) := by
  obtain ⟨hn,r,he,h⟩ := return_derivative hh hk hd hw hp
  have hz := (periodic_root hh hk.toData hd hw hp).1
  refine ⟨r,he,?_⟩
  rw [h.deriv,he]
  exact ⟨Real.exp_pos _,hn,(normal_multiplier (i := i) hh hk hw hz).2.2,
    joint_variational_solution (i := i) hh hk hw hz⟩

theorem joint_with_hyperbolic_circles :
    ∃ F : ℕ → ℂ → ℂ, Complete Difference (fun i => ODE.LAS (F i)) ∧
      ∀ i, ContDiff ℝ ∞ (F i) ∧ (∀ n, iteratedFDeriv ℝ n (F i) 0 = 0) ∧
        (∃ L, LipschitzWith L (F i)) ∧ (∀ z, F i z = 0 ↔ z = 0) ∧
        ∃ f : Evolution ℂ, ODE.Realizes f (F i) ∧ f.Solves (F i) ∧ f.ForwardComplete ∧
          SmallHyperbolic f (F i) ∧ ∀ w, w ≠ 0 → f.Returns w →
            Hyperbolic f (F i) w ∧ NormalReturn (F i) w := by
  obtain ⟨H,K,hh,hk,hs,hl,hc⟩ := joint_theorem
  refine ⟨jointField H K,hc,fun i => ?_⟩
  obtain ⟨g,hg,ht,hr⟩ := orbit_model hh hk.toData i.unpair.1 i.unpair.2
  have hz : ∀ z, jointField H K i z = 0 ↔ z = 0 := equilibrium hh hk.toData _ _
  obtain ⟨L,hL⟩ := hl i
  obtain ⟨f,hf,hd,hfc⟩ := Multiplier.model hL.locallyLipschitz ((hz 0).mpr rfl)
    (fun x => ⟨_,hg.solve x (ht x)⟩)
  have hp (w : ℂ) (hw : w ≠ 0) := joint_hyperbolic hh hk hd hw
  refine ⟨(hs i).1,(hs i).2,⟨L,hL⟩,hz,f,hf,hd,hfc,Multiplier.small hp,
    fun w hw hw' => ⟨hp w hw hw',?_⟩⟩
  obtain ⟨T,hT,_,he⟩ := hw'
  have hm := hg.maximal w _ (hf.solve w (hfc w)) T hT.le
  have hr' := (hr w hw).mp ⟨T,hT,hm.1,hm.2.trans he⟩
  obtain ⟨hT',hd',h0,he',ho,hv,v,hv0,hvd,_⟩ := variation (i := i) hh hk hw hr'
  obtain ⟨hμ,hμ',hm'⟩ := normal_multiplier (i := i) hh hk hw hr'
  have hZ := joint_variational_solution (i := i) hh hk hw hr'
  refine ⟨_,_,hT',hμ,hμ',h0,he',ho,hm',hZ,_,v,hd',hv,hv0,hvd,?_⟩
  rw [scalar_solution hvd,hv0,mul_one]

end Joint
end Plane
