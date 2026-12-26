import Plane.BlowupLift

/-! # Eventual sign relative to an analytic graph -/
noncomputable section
namespace Plane.BlowupLift
open Filter Set Topology

theorem analytic_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E → ℝ} {p : E} (hx : AnalyticAt ℝ x p) (hy : AnalyticAt ℝ y p) :
    AnalyticAt ℝ (fun q => Complex.mk (x q) (y q)) p := by
  simp only [Complex.mk_eq_add_mul_I]
  exact ((Complex.ofRealCLM.analyticAt _).comp hx).add
    (((Complex.ofRealCLM.analyticAt _).comp hy).mul analyticAt_const)

theorem deriv_pair {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => Complex.mk (x s) (y s)) (Complex.mk x' y') t := by
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hx).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hy).mul_const Complex.I)

variable {F : ℂ → ℂ} {z : ℝ → ℂ} {a g : ℝ → ℝ}
theorem Arc.re (h : Arc F z a) : Tendsto (fun t => (z t).re) atTop (𝓝 0) :=
  Complex.continuous_re.continuousAt.tendsto.comp h.limit
theorem Arc.im (h : Arc F z a) : Tendsto (fun t => (z t).im) atTop (𝓝 0) :=
  Complex.continuous_im.continuousAt.tendsto.comp h.limit
theorem Arc.cont (h : Arc F z a) : ∀ᶠ t in atTop, ContinuousAt z t :=
  h.regular.mono fun _ h => h.2.2.2.continuousAt
theorem Arc.cont_re (h : Arc F z a) : ∀ᶠ t in atTop, ContinuousAt (fun t => (z t).re) t :=
  h.cont.mono fun _ h => Complex.continuous_re.continuousAt.comp h

def normal (F : ℂ → ℂ) (g : ℝ → ℝ) (w : ℂ) :=
  (F w).im - deriv g w.re * (F w).re

theorem Arc.graph_deriv (h : Arc F z a) (hg : AnalyticAt ℝ g 0) :
    ∀ᶠ t in atTop, HasDerivAt (fun s => (z s).im - g (z s).re)
      (a t * normal F g (z t)) t := by
  filter_upwards [h.regular,h.re.eventually hg.eventually_analyticAt] with t ht hq
  have hx := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht.2.2.2
  have hy := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ht.2.2.2
  have hd : HasDerivAt g (deriv g (Complex.reCLM (z t))) (Complex.reCLM (z t)) :=
    hq.differentiableAt.hasDerivAt
  have hh := hy.sub (hd.comp t hx)
  convert! hh using 1
  simp [normal]
  ring

theorem Arc.graph (h : Arc F z a) (hn : ∀ᶠ t in atTop, (z t).re ≠ 0)
    (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0) :
    FixedSign (fun t => (z t).im - g (z t).re) := by
  have hg' : AnalyticAt ℝ (fun w : ℂ => deriv g w.re) 0 :=
    (show AnalyticAt ℝ (deriv g) (Complex.reCLM 0) from hg.deriv).comp
      (Complex.reCLM.analyticAt 0)
  have hN : AnalyticAt ℝ (normal F g) 0 :=
    ((Complex.imCLM.analyticAt _).comp h.analytic).sub
      (hg'.mul
        ((Complex.reCLM.analyticAt _).comp h.analytic))
  let P (r : ℝ) := Complex.mk r (g r)
  have hp : AnalyticAt ℝ P 0 := analytic_pair analyticAt_id hg
  have hp0 : P 0 = 0 := Complex.ext rfl hg0
  have hs := analytic_sign ((show AnalyticAt ℝ (normal F g) (P 0) by rwa [hp0]).comp hp)
    h.re h.cont_re hn
  rcases hs with hz|hs
  · obtain ⟨K,S,hS,hK⟩ := (hN.contDiffAt (n := 1)).exists_lipschitzOnWith
    have hP : Tendsto (fun t => P (z t).re) atTop (𝓝 0) :=
      hp0 ▸ hp.continuousAt.tendsto.comp h.re
    apply fixed_of_bound (h.graph_deriv hg) (a := fun t => ‖a t‖ * (K:ℝ))
      (h.regular.mono fun _ h => h.2.2.1.norm.mul continuousAt_const)
    filter_upwards [hz,h.limit.eventually_mem hS,hP.eventually_mem hS] with t ht hx hy
    have hh := lipschitzOnWith_iff_norm_sub_le.mp hK hx hy
    have he : z t - P (z t).re = (((z t).im - g (z t).re : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [P]
    rw [show normal F g (P (z t).re) = 0 from ht,sub_zero,he,norm_mul,
      Complex.norm_real,Complex.norm_I,mul_one] at hh
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  have he (t : ℝ) (ht : (z t).im - g (z t).re = 0) : z t = P (z t).re :=
    Complex.ext rfl (sub_eq_zero.mp ht)
  have ha := strict (u := a) (h.regular.mono fun _ ht => ht.2.2.1)
    (h.regular.mono fun _ ht => ht.2.1)
  apply fixed_of_crossings (h.graph_deriv hg)
  rcases ha with ha|ha <;> rcases hs with hs|hs
  · left; filter_upwards [ha,hs] with t ht hs hh
    exact mul_pos ht (by rw [he t hh]; exact hs)
  · right; filter_upwards [ha,hs] with t ht hs hh
    exact mul_neg_of_pos_of_neg ht (by rw [he t hh]; exact hs)
  · right; filter_upwards [ha,hs] with t ht hs hh
    exact mul_neg_of_neg_of_pos ht (by rw [he t hh]; exact hs)
  · left; filter_upwards [ha,hs] with t ht hs hh
    exact mul_pos_of_neg_of_neg ht (by rw [he t hh]; exact hs)

end Plane.BlowupLift
