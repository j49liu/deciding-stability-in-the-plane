import Plane.CircuitSpeed

/-! # The two limiting section labels on the cut -/
noncomputable section
namespace Plane.Foliate.Circuit
open Euler.Net AlgebraicSeries Resolve Filter Topology Set BlowupLift BlowupJet Edge
open Monodromy

variable {α : Type*} {C : Labels α} {V : ℂ → ℂ} {F : Pt → Pt} {A : Jet}
  {c : ℝ} {m : ℕ} {v : ℂ} {f : Evolution ℂ}

def sideLabel (f : Evolution ℂ) (v : ℂ) (r : ℝ) : ℝ → ℝ :=
  if 0 < r then fun y => label f v (Slit.pt v y) else id

private theorem endpoint {x r : ℝ} {q : ℝ → ℂ} {a : ℝ → ℝ}
    (hd : f.Solves V) (hl : LocallyLipschitz V) (hv : Radial v c)
    (hx : 0 < x) (hr : r ≠ 0) (h0 : q 0 = ⟨x,0⟩)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, 0 < (q t).re ∧ (q t).im = r*t ∧
      ContinuousAt a t ∧ 0 < a t ∧ HasDerivAt (Chart.project ⟨false,c⟩ ∘ q)
        ((r * a t) • V (Chart.project ⟨false,c⟩ (q t))) t) :
    label f v (Chart.project ⟨false,c⟩ (q 1)) = sideLabel f v r (v.re⁻¹*x) := by
  let z := Chart.project ⟨false,c⟩ ∘ q
  have he : z 0 = Slit.pt v (v.re⁻¹*x) := by
    unfold z
    rw [Function.comp_apply,h0,hv.project]
  have hp := mul_pos (inv_pos.mpr hv.pos) hx
  have ha (t) (ht : t ∈ Ioc (0:ℝ) 1) : ¬On v (z t) := by
    obtain ⟨h,hi,_⟩ := hw t (Ioc_subset_Icc_self ht)
    exact (hv.outside (d := c) (w := q t) h.ne' (fun _ => by
      rw [hi]
      simpa using mul_ne_zero hr ht.1.ne')).2
  have hc : ContinuousOn a (Icc 0 1) :=
    fun t ht => (hw t ht).2.2.1.continuousWithinAt
  unfold sideLabel
  split
  next h =>
    have hu := label_depart hd hl one_pos (z := z) (hc.const_mul r)
      (fun t ht => mul_pos h (hw t ht).2.2.2.1)
      (fun t ht => (hw t ht).2.2.2.2) ha
    rw [he] at hu
    exact hu.symm
  next h =>
    have hu := label_reverse hd hl one_pos (v := v) (z := z) (hc.const_mul (-r))
      (fun t ht => mul_pos (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hr)) (hw t ht).2.2.2.1)
      (fun t ht => by rw [neg_mul,neg_neg]; exact (hw t ht).2.2.2.2)
      (fun t ht => ha t (Ioo_subset_Ioc_self ht)) ⟨_,hp,he⟩
    rw [he,Monodromy.norm_pt hv.unit hp.le] at hu
    exact hu

theorem Cut.side (h : Cut V c m A F) (hd : f.Solves V) (hl : LocallyLipschitz V)
    (hv : Radial v c) (hc : Admissible C) :
    ∀ᶠ r in 𝓝[≠] (0:ℝ),
      X C (pull (label f v) false c) false r = C.tag (sideLabel f v r) := by
  obtain ⟨z,hz,hx,hd'⟩ := Edge.chart h.expansion h.axis h.positive.ne' false
  have hm := (path_near hz false).eventually h.near
  have ha : ∀ᶠ r in 𝓝 (0:ℝ), AnalyticAt ℝ z (0,r) :=
    (show Tendsto (fun r : ℝ => ((0:ℝ),r)) (𝓝 0) (𝓝 0) from
      tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz.eventually_analyticAt
  filter_upwards [self_mem_nhdsWithin,((segment (hm.and hd')).and ha).filter_mono
    nhdsWithin_le_nhds] with r hr hu
  rw [← Edge.tag (i := false) hc hu.2,← C.scale (sideLabel f v r) (inv_pos.mpr hv.pos)]
  apply hc.congr
  filter_upwards [hu.1,hx.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with x ht h0 hp
  let q : ℝ → ℂ := fun t => path z false x (r*t)
  have h₀ : q 0 = ⟨x,0⟩ := by simp only [q,mul_zero,h0,sign,Bool.false_eq_true,ite_false,one_mul]
  change 0 < x at hp
  have he : q 1 = path z false x r := by simp [q]
  rw [← he]
  apply endpoint hd hl hv hp hr h₀ (a := fun t => rate F m (q t))
  intro t ht'
  obtain ⟨⟨hy,hc',hdv⟩,hp'⟩ := ht t ht'
  have hv' : 0 < (q t).re := by
    simpa [q,path,point,sign] using mul_pos hp (Real.exp_pos (z (x,r*t)))
  refine ⟨hv',rfl,lift_time ?_ hv' hy hc' hdv⟩
  have hh := hp'.scomp t ((hasDerivAt_id' t).const_mul r)
  simpa only [Function.comp_def,mul_one,smul_smul] using hh

end Plane.Foliate.Circuit
