import Plane.BlowupLift

/-! # Differentiation of an arbitrary continuous polar lift -/
noncomputable section
namespace Plane.BlowupLift
open Filter Topology Set

def unit (r : ℝ) : ℂ := Complex.exp (r * Complex.I)
def Polar (z : ℝ → ℂ) (u : ℝ → ℝ) :=
  ∀ᶠ t in atTop, ContinuousAt u t ∧ z t = (‖z t‖ : ℂ) * unit (u t)

def angular (F : ℂ → ℂ) (w : ℂ) := (F w).im * w.re - (F w).re * w.im

variable {z : ℝ → ℂ} {F : ℂ → ℂ} {a u : ℝ → ℝ}

theorem analytic_angular (ha : AnalyticAt ℝ F 0) : AnalyticAt ℝ (angular F) 0 :=
  (((Complex.imCLM.analyticAt _).comp ha).mul (Complex.reCLM.analyticAt _)).sub
    (((Complex.reCLM.analyticAt _).comp ha).mul (Complex.imCLM.analyticAt _))

theorem unit_dist (r c : ℝ) : ‖unit r - unit c‖ ≤ ‖r-c‖ := by
  have he : unit r - unit c = (Complex.exp (Complex.I * (↑(r-c) : ℂ)) - 1) * unit c := by
    unfold unit
    rw [Complex.ofReal_sub,mul_sub,mul_comm Complex.I,mul_comm Complex.I,Complex.exp_sub,
      sub_mul,one_mul,div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  rw [he,norm_mul,unit,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem remainder (r c : ℝ) :
    unit r * (unit c)⁻¹ = unit (r-c) := by
  simp only [unit,Complex.ofReal_sub,sub_mul,Complex.exp_sub,div_eq_mul_inv]

theorem Arc.polar_deriv (h : Arc F z a) (hu : Polar z u) :
    ∀ᶠ t in atTop, HasDerivAt u (a t * angular F (z t) / ‖z t‖^2) t := by
  filter_upwards [h.regular,hu,tail_eq' hu,tail_eq' h.regular] with t ht hut hU hZ
  let w := (unit (u t))⁻¹
  have hn : w ≠ 0 := inv_ne_zero (Complex.exp_ne_zero _)
  have hs : z t * w ∈ Complex.slitPlane := by
    rw [hut.2,mul_assoc,mul_inv_cancel₀ (show unit (u t) ≠ 0 from Complex.exp_ne_zero _),mul_one]
    exact Complex.ofReal_mem_slitPlane.mpr (norm_pos_iff.mpr ht.1)
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    ((ht.2.2.2.mul_const w).clog_real hs)
  rw [mul_div_mul_right _ _ hn] at hd
  have he : u =ᶠ[𝓝 t] (fun s => (Complex.log (z s*w)).im + u t) := by
    have hm : ∀ᶠ s in 𝓝 t, u s - u t ∈ Ioo (-Real.pi) Real.pi :=
      (hut.1.sub continuousAt_const).eventually
        (Ioo_mem_nhds (by simpa using neg_lt_zero.mpr Real.pi_pos) (by simpa using Real.pi_pos))
    filter_upwards [hm,hU,hZ] with s hs hs' hs''
    rw [hs'.2,mul_assoc,show unit (u s)*w = unit (u s - u t) from remainder _ _,
      Complex.log_im,Complex.arg_real_mul _ (norm_pos_iff.mpr hs''.1),unit,Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨hs.1,hs.2.le⟩,sub_add_cancel]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! hd.add_const (u t) using 1
  simp [angular,Complex.div_im,Complex.normSq_eq_norm_sq]
  ring
where
  tail_eq' {P : ℝ → Prop} (h : ∀ᶠ t in atTop, P t) :
      ∀ᶠ t in atTop, ∀ᶠ s in 𝓝 t, P s := by
    obtain ⟨r,hr⟩ := eventually_atTop.mp h
    filter_upwards [eventually_gt_atTop r] with t ht
    exact (lt_mem_nhds ht).mono fun _ hs => hr _ hs.le

end Plane.BlowupLift
