import Plane.WeakStep

/-!
# Finite analytic normalization at a weak corner

For any specified n the x-coordinate change fixes both axes pointwise.
The new logarithmic x-velocity is g(x) + x^n R(x,y), where g is the
original restriction to the horizontal edge. The stronger intermediate
form retains a factor y in the remainder.
-/
noncomputable section
namespace Plane.Weak
open Filter Topology

variable {f g : P → ℝ} {e : OpenPartialHomeomorph P P}

theorem Conjugates.inverse_origin (he : Conjugates f g e) : e.symm 0 = 0 := by
  calc
    _ = e.symm (e 0) := congrArg e.symm he.origin.symm
    _ = 0 := e.left_inv he.source

theorem Conjugates.inverse_push (he : Conjugates f g e) :
    ∀ᶠ w in 𝓝 (0:P), fderiv ℝ e.symm w (field g w) = field f (e.symm w) := by
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [he.inverse_origin] using he.inverse.continuousAt.tendsto
  have hh : ∀ᶠ z in 𝓝 (0:P), e.symm (e z) = z :=
    (e.open_source.eventually_mem he.source).mono fun _ hz => e.left_inv hz
  have hu : (0:P) ∈ e.target := he.origin ▸ e.map_source he.source
  filter_upwards [ht.eventually he.push, ht.eventually hh.eventually_nhds,
    ht.eventually he.analytic.eventually_analyticAt, he.inverse.eventually_analyticAt,
    e.open_target.eventually_mem hu] with w hp hlocal h₁ h₂ hw
  have hd : DifferentiableAt ℝ e.symm (e (e.symm w)) := by
    rw [e.right_inv hw]
    exact h₂.differentiableAt
  have hi : e.symm ∘ e =ᶠ[𝓝 (e.symm w)] id := hlocal
  have hx := congrArg (fun L : P →L[ℝ] P => L (field f (e.symm w))) (hi.fderiv_eq (𝕜 := ℝ))
  simp only [fderiv_comp _ hd h₁.differentiableAt,ContinuousLinearMap.comp_apply,hp,
    e.right_inv hw,fderiv_id,ContinuousLinearMap.id_apply] at hx
  exact hx

theorem Conjugates.trajectories (he : Conjugates f g e) :
    ∀ᶠ z in 𝓝 (0:P), ∀ (c : ℝ → P) (t : ℝ), c t = z → HasDerivAt c (field f z) t →
      HasDerivAt (e ∘ c) (field g (e z)) t := by
  filter_upwards [he.push,he.analytic.eventually_analyticAt] with z hp ha c t hct hd
  subst z
  exact hp ▸ ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd

theorem Conjugates.inverse_trajectories (he : Conjugates f g e) :
    ∀ᶠ w in 𝓝 (0:P), ∀ (c : ℝ → P) (t : ℝ), c t = w → HasDerivAt c (field g w) t →
      HasDerivAt (e.symm ∘ c) (field f (e.symm w)) t := by
  filter_upwards [he.inverse_push,he.inverse.eventually_analyticAt] with w hp ha c t hct hd
  subst w
  exact hp ▸ ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd

def edge (f : P → ℝ) (x : ℝ) := f (x,0)

theorem edge_analytic (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ (edge f) 0 :=
  hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

theorem normalize_model (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (n : ℕ) :
    ∃ (e : OpenPartialHomeomorph P P) (R : P → ℝ),
      AnalyticAt ℝ R 0 ∧ Conjugates f (model (edge f) n R) e := by
  induction n with
  | zero =>
    obtain ⟨R,hr,he⟩ := split_y hf
    exact ⟨_,R,hr,Conjugates.refl (by simpa [model,edge,Filter.EventuallyEq] using he)⟩
  | succ n ih =>
    obtain ⟨d,R,hr,hd⟩ := ih
    obtain ⟨b,E,Q,_,_,_,_,hq,he⟩ := step (edge_analytic hf) hz hr n
    exact ⟨_,Q,hq,hd.trans he⟩

theorem normalize (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (n : ℕ) :
    ∃ (e : OpenPartialHomeomorph P P) (R : P → ℝ), AnalyticAt ℝ R 0 ∧
      (∀ x, R (x,0) = 0) ∧ Conjugates f (fun w => f (w.1,0) + w.1^n * R w) e := by
  obtain ⟨d,Q,hq,hd⟩ := normalize_model hf hz n
  refine ⟨d,fun w => w.2 * Q w,analyticAt_snd.fun_mul hq,fun x => zero_mul _,?_⟩
  have h : model (edge f) n Q = fun w => f (w.1,0) + w.1^n * (w.2 * Q w) := by
    funext w
    simp [model,edge,mul_assoc]
  rwa [← h]

end Plane.Weak
