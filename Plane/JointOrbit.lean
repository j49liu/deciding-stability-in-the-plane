import Plane.JointFamily
import Plane.JointCycles
import Plane.FlowChart

/-! # Periodic orbits in the difference-class reduction -/
noncomputable section
namespace Plane.Joint
open Escape Evolution

variable {U V : ℕ → ℕ → Prop} {H : Formula} {K : ℕ → ℝ → ℝ}

theorem orbit_model (hh : BandScore U H) (hk : Cross.Data V K) (e j : ℕ) :
    ∃ g : Evolution ℂ, ODE.Realizes g (invField (rescaled (K j) (aux H e))) ∧
      g.ForwardComplete ∧ ∀ x, x ≠ 0 → (g.Returns x ↔ K j (‖invPoint x‖^2) = 1) := by
  obtain ⟨L,hL⟩ := rescaled_lip hh hk e j
  obtain ⟨f,b,g,hf,_,hi,hg,_⟩ := LocalFlow.inverted_exists_lip (rescaled_zero _ _ _) hL
  have hs (x : ℂ) : ODE.Solves (rescaled (K j) (aux H e)) x (f.run x) :=
    ⟨f.start x, fun t ht => (hf x t ht (hi.original x t ht)).hasDerivWithinAt⟩
  have ho : ODE.Realizes f (rescaled (K j) (aux H e)) :=
    ⟨fun x _ => hs x,fun x γ hγ t ht =>
      ⟨hi.original x t ht,(hs x).unique hγ hL.locallyLipschitz ht⟩⟩
  exact ⟨g,hg,hi.inverted,fun _ hx => inverted_returns_iff hh hf ho hi hx⟩

theorem equilibrium (hh : BandScore U H) (hk : Cross.Data V K) (e j : ℕ) (z : ℂ) :
    invField (rescaled (K j) (aux H e)) z = 0 ↔ z = 0 := by
  refine ⟨fun hz => ?_,by rintro rfl; simp⟩
  by_contra hn
  obtain ⟨g,ho,hg,hp⟩ := orbit_model hh hk e j
  have hc : ODE.Solves (invField (rescaled (K j) (aux H e))) z (fun _ => z) :=
    ⟨rfl,fun t _ => by simpa [hz] using hasDerivWithinAt_const t (Set.Ici (0:ℝ)) z⟩
  have hr := (hp z hn).mp
    ⟨1,zero_lt_one,hg z 1 zero_le_one,(ho.maximal z _ hc 1 zero_le_one).2⟩
  have hi : rescaled (K j) (aux H e) (invPoint z) = 0 :=
    (PolynomialChart.invField_eq_zero_iff hn _).mp hz
  have hu : invPoint z ≠ 0 := fun h => hn (invPoint_zero_iff.mp h)
  simp only [rescaled,combined,hr,sub_self,Complex.ofReal_zero,zero_mul,zero_add] at hi
  simp [hu] at hi

end Plane.Joint
