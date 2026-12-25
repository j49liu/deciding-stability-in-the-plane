import Plane.OscFamily
import Plane.Orbit

/-! # The oscillator classification for integral curves -/

open Set Filter Topology
open Plane.Evolution

namespace Plane.Oscillator

variable {a : ℝ → ℝ} {f : Evolution ℂ}

theorem field_smooth {n : WithTop ℕ∞} (h : ContDiff ℝ n a) :
    ContDiff ℝ n (field a) := by
  have hx : ContDiff ℝ n (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have hy : ContDiff ℝ n (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hd : ContDiff ℝ n damping := by unfold damping; fun_prop
  have ha : ContDiff ℝ n (acceleration a) :=
    (((hd.comp hx).neg).mul hy).sub (h.comp hx)
  have heq : field a = fun z => (z.im : ℂ) + (acceleration a z : ℂ) * Complex.I := by
    funext z
    exact (Complex.re_add_im (field a z)).symm
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp hy).add
    ((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const)

theorem field_sole (ha : Restoring a) (z : ℂ) : field a z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h1 : z.im = 0 := congrArg Complex.re h
    have h2 : acceleration a z = 0 := congrArg Complex.im h
    simp only [acceleration,h1,mul_zero,zero_sub,neg_eq_zero] at h2
    refine Complex.ext ?_ h1
    change z.re = 0
    by_contra hn
    have hh := ha.strict _ hn
    simp [h2] at hh
  · intro h
    apply Complex.ext <;> simp [field,acceleration,h,ha.zero]

theorem realizes (hs : ContDiff ℝ 1 a) (ha : Restoring a) (h : f.Solves (field a)) :
    ODE.Realizes f (field a) := by
  have hp : PartialModel f a 1 := model_of_solves (Or.inl rfl) (by simpa using h)
  have hf := hp.complete ha
  have sol (z : ℂ) : ODE.Solves (field a) z (f.run z) :=
    ⟨f.start z,fun t ht => (h z t ht (hf _ _ ht)).hasDerivWithinAt⟩
  exact ⟨fun z _ => sol z,fun z _ hγ t ht =>
    ⟨hf _ _ ht,(sol z).unique hγ (field_smooth hs).locallyLipschitz ht⟩⟩

theorem Family.ode_classification {k N : ℕ} {H : ℕ → ℝ → ℝ} (s : Family k H N)
    (f : ℕ → Evolution ℂ)
    (hf : ∀ e, (f e).Solves (field (restoringForce H N e))) :
    Index.Complete Scalar.PiTwo (fun e => ODE.GAS (field (restoringForce H N e))) := by
  have he (e : ℕ) : ODE.GAS (field (restoringForce H N e)) ↔ (f e).GAS :=
    (realizes ((force_smooth (s.crossing.smooth e) N).of_le le_top)
      (s.restoring e) (hf e)).gas.symm
  simp only [he]
  exact s.classification f hf

end Plane.Oscillator
