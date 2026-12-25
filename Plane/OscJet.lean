import Plane.OscComplete
import Plane.OscGrowth
import Plane.FlowDerivative

/-! # Entire extension, negative divergence and a common finite jet -/

open Set Filter Topology
open Plane.Evolution

namespace Plane.Oscillator

variable {K : ℝ → ℝ} {f : Evolution ℂ} {a : ℝ → ℝ} {N k : ℕ} {σ : ℝ}

noncomputable def divergence (F : ℂ → ℂ) (z : ℂ) :=
  deriv (fun x => (F ⟨x,z.im⟩).re) z.re +
    deriv (fun y => (F ⟨z.re,y⟩).im) z.im

theorem field_divergence (a : ℝ → ℝ) (z : ℂ) :
    divergence (field a) z = -damping z.re := by
  change deriv (fun _ : ℝ => z.im) z.re +
    deriv (fun y => -damping z.re * y - a z.re) z.im = -damping z.re
  rw [deriv_const,zero_add]
  simp

theorem field_divergence_neg (a : ℝ → ℝ) (z : ℂ) : divergence (field a) z < 0 :=
  (field_divergence a z).trans_lt (neg_neg_of_pos (damping_pos _))

theorem model_of_solves (hs : σ = 1 ∨ σ = -1)
    (h : f.Solves (fun z => σ • field a z)) : PartialModel f a σ := by
  refine ⟨hs,?_,?_⟩
  · intro z t ht hl
    have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h z t ht hl)
    simpa [Complex.smul_re,field,Function.comp_def] using he
  · intro z t ht hl
    have he := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h z t ht hl)
    simpa [Complex.smul_im,field,Function.comp_def] using he

theorem force_entire {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (h : ∀ t : ℝ, G t = K t) (N : ℕ) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ ∀ x : ℝ, A x = force (score K) N x := by
  let A := fun z : ℂ => z * Complex.exp (-(z^2)) +
    z^(2*N+1) * Complex.exp (-((z*(G (z^2) - 1))^2))
  refine ⟨A,by unfold A; fun_prop,fun x => ?_⟩
  unfold A force score damping
  have he : G ((x:ℂ)^2) = (K (x^2) : ℂ) := by rw [← Complex.ofReal_pow]; exact h _
  push_cast
  rw [he]

theorem force_jet (h : ContDiff ℝ ⊤ K) (hk : k ≤ 2*N) :
    iteratedDeriv k (force (score K) N) 0 = iteratedDeriv k (fun x => x * damping x) 0 := by
  let u (x : ℝ) := x * damping x
  let v (x : ℝ) := x^(2*N+1)
  let w (x : ℝ) := damping (score K x)
  have hu : ContDiffAt ℝ k u 0 := by unfold u damping; fun_prop
  have hv : ContDiffAt ℝ k v 0 := by unfold v; fun_prop
  have hw : ContDiffAt ℝ k w 0 := by
    have hc := h.of_le (show (k : WithTop ℕ∞) ≤ ⊤ by simp)
    unfold w damping score
    fun_prop
  change iteratedDeriv k (u + v*w) 0 = iteratedDeriv k u 0
  have hvw : ContDiffAt ℝ k (v*w) 0 := hv.mul hw
  rw [iteratedDeriv_add hu hvw,iteratedDeriv_mul hv hw]
  suffices hsum : ∀ i ∈ Finset.range (k+1), iteratedDeriv i v 0 = 0 by
    rw [Finset.sum_eq_zero fun i hi => by rw [hsum i hi,mul_zero,zero_mul],add_zero]
  intro i hi
  have hi' := Finset.mem_range.mp hi
  unfold v
  rw [iteratedDeriv_pow,zero_pow (by omega),mul_zero]

theorem force_smooth (h : ContDiff ℝ ⊤ K) (N : ℕ) :
    ContDiff ℝ ⊤ (force (score K) N) := by
  unfold force score damping
  fun_prop

end Plane.Oscillator
