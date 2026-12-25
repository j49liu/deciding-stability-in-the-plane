import Plane.RotationDefs

/-! # Removing the polar singularity by shifting the Cartesian Taylor series -/

noncomputable section
namespace Plane.Return.Rotation
open Filter Set Topology Metric Real
open Plane.Cutoff (spin spin_norm)

def rate (F : ℂ → ℂ) (t r : ℝ) :=
  r * (F (spin r t) / spin r t).re / (F (spin r t) / spin r t).im

namespace Polar
abbrev Matrix := XY → XY →L[ℂ] XY

def unit (t : ℂ) := (Complex.cos t,Complex.sin t)
def point (w : XY) := w.2 • unit w.1
def divided (A : Matrix) (w : XY) := A (point w) (unit w.1)
def rad (A : Matrix) (w : XY) :=
  (divided A w).1 * Complex.cos w.1 + (divided A w).2 * Complex.sin w.1
def ang (A : Matrix) (w : XY) :=
  (divided A w).2 * Complex.cos w.1 - (divided A w).1 * Complex.sin w.1
def rhs (A : Matrix) (w : XY) := w.2 * rad A w / ang A w

variable {F : ℂ → ℂ} {A : Matrix}

lemma divided_analytic (ha : AnalyticAt ℂ A 0) (t : ℂ) :
    AnalyticAt ℂ (divided A) (t,0) := by
  have hc : AnalyticAt ℂ (fun w : XY => Complex.cos w.1) (t,0) :=
    Complex.analyticAt_cos.comp analyticAt_fst
  have hs : AnalyticAt ℂ (fun w : XY => Complex.sin w.1) (t,0) :=
    Complex.analyticAt_sin.comp analyticAt_fst
  have hp : AnalyticAt ℂ point (t,0) := analyticAt_snd.fun_smul (hc.prod hs)
  have hh : AnalyticAt ℂ A (point (t,0)) := by simpa [point] using ha
  have hev (z : XY) : AnalyticAt ℂ (fun w => A (point w) z) (t,0) :=
    ((ContinuousLinearMap.apply ℂ XY z).analyticAt _).comp (hh.comp hp)
  refine ((hc.fun_smul (hev (1,0))).fun_add (hs.fun_smul (hev (0,1)))).congr ?_
  filter_upwards with w
  change Complex.cos w.1 • A (point w) (1,0) + Complex.sin w.1 • A (point w) (0,1) = _
  rw [← map_smul,← map_smul,← map_add]
  simp [divided,unit,Prod.smul_mk]

lemma components (ha : AnalyticAt ℂ A 0) (t : ℂ) :
    AnalyticAt ℂ (rad A) (t,0) ∧ AnalyticAt ℂ (ang A) (t,0) := by
  have hv := divided_analytic ha t
  have hx := analyticAt_fst.comp hv
  have hy := analyticAt_snd.comp hv
  have hc : AnalyticAt ℂ (fun w : XY => Complex.cos w.1) (t,0) :=
    Complex.analyticAt_cos.comp analyticAt_fst
  have hs : AnalyticAt ℂ (fun w : XY => Complex.sin w.1) (t,0) :=
    Complex.analyticAt_sin.comp analyticAt_fst
  exact ⟨(hx.fun_mul hc).fun_add (hy.fun_mul hs),(hy.fun_mul hc).fun_sub (hx.fun_mul hs)⟩

theorem coordinates (h : Field F) :
    ∃ A : Matrix, AnalyticAt ℂ A 0 ∧ ∃ δ > (0:ℝ), ∀ r ∈ Ioo 0 δ, ∀ t : ℝ,
      rad A (t,r) = ↑(F (spin r t) / spin r t).re ∧
      ang A (t,r) = ↑(F (spin r t) / spin r t).im := by
  obtain ⟨g,hg,he⟩ := h.hol
  have hz : g 0 = 0 := by simpa [h.zero] using! he.self_of_nhds
  obtain ⟨A,hA,hg'⟩ := factor hg hz
  let k (z : ℂ) : XY := (z.re,z.im)
  have hk : Tendsto k (𝓝 0) (𝓝 0) := by
    have hc : Continuous k := by unfold k; fun_prop
    simpa [k] using! (hc.tendsto 0)
  obtain ⟨δ,hδ,hv⟩ := Metric.eventually_nhds_iff.mp (he.and (hk.eventually hg'))
  refine ⟨A,hA,δ,hδ,fun r hr t => ?_⟩
  let z := spin r t
  have hn : ‖z‖ = r := spin_norm hr.1.le t
  have hx : z.re = r*cos t := by simp [z,spin,Complex.exp_ofReal_mul_I_re]
  have hy : z.im = r*sin t := by simp [z,spin,Complex.exp_ofReal_mul_I_im]
  have hh := hv (show dist z 0 < δ by rw [dist_zero_right,hn];exact hr.2)
  have hp : k z = point (t,r) := by simp [k,hx,hy,point,unit,Prod.smul_mk]
  have hu : ((↑(F z).re,↑(F z).im) : XY) = (r:ℂ) • divided A (t,r) := by
    have hh' := hh.1.symm.trans hh.2
    rw [hp] at hh'
    rw [hh']
    exact map_smul (A (point (t,r))) (r:ℂ) (unit t)
  have h₁ : ((F z).re:ℂ) = r * (divided A (t,r)).1 := congrArg Prod.fst hu
  have h₂ : ((F z).im:ℂ) = r * (divided A (t,r)).2 := congrArg Prod.snd hu
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  change rad A (t,r) = ((F z / z).re:ℂ) ∧ ang A (t,r) = ((F z / z).im:ℂ)
  rw [Complex.div_re,Complex.div_im,Complex.normSq_eq_norm_sq,hn,hx,hy]
  push_cast
  rw [h₁,h₂,rad,ang]
  constructor <;> field_simp

theorem equation (h : Field F) :
    ∃ g : XY → ℂ, (∀ t : ℝ, AnalyticAt ℂ g (t,0)) ∧
      ∃ δ > (0:ℝ), ∀ r ∈ Ico 0 δ, ∀ t : ℝ, g (t,r) = ↑(rate F t r) := by
  obtain ⟨A,hA,δ,hδ,hh⟩ := coordinates h
  refine ⟨rhs A,fun t => ?_,δ,hδ,fun r hr t => ?_⟩
  · have hc : Tendsto (fun r : ℝ => spin r t) (𝓝[>] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      have hs : Continuous (fun r : ℝ => spin r t) := by unfold spin; fun_prop
      refine ⟨by simpa [spin] using ((hs.tendsto 0).mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)),?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact norm_pos_iff.mp (by rw [spin_norm (le_of_lt hr)];exact hr)
    have hlim : Tendsto (fun r : ℝ => ang A (t,r)) (𝓝[>] 0) (𝓝 1) := by
      have hu := (Complex.continuous_ofReal.comp Complex.continuous_im).continuousAt.tendsto.comp
        (h.ratio_limit.comp hc)
      refine (show Tendsto _ _ (𝓝 (1:ℂ)) by simpa using hu).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr using (hh r hr t).2.symm
    have hcont : Tendsto (fun r : ℝ => ((t:ℂ),(r:ℂ))) (𝓝[>] 0) (𝓝 ((t:ℂ),0)) :=
      tendsto_const_nhds.prodMk_nhds (by simpa using
        ((Complex.continuous_ofReal.tendsto 0).mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)))
    have hv := components hA t
    have hz : ang A (t,0) = 1 :=
      tendsto_nhds_unique (hv.2.continuousAt.tendsto.comp hcont) hlim
    exact (analyticAt_snd.fun_mul hv.1).fun_div hv.2 (by rw [hz];exact one_ne_zero)
  · rcases hr.1.eq_or_lt with hr'|hr'
    · rw [← hr']; simp [rhs,rate]
    rw [rhs,(hh r ⟨hr',hr.2⟩ t).1,(hh r ⟨hr',hr.2⟩ t).2,rate]
    push_cast
    rfl

end Polar
end Plane.Return.Rotation
