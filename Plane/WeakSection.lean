import Plane.WeakTransition
import Plane.CircuitEdgeFlow

/-!
# Comparing horizontal and curved exit sections

Straightening the corner changes the exit section. A regular flow box
with x as clock identifies the curved exit with a vertical section by
an analytic reparametrization whose derivative at the edge is one.
-/
noncomputable section
namespace Plane.Weak
open Filter Topology Set Real
open Foliate.Circuit (Admissible Labels)

def Constant (f L : P → ℝ) (U : Set P) :=
  ∀ w : ℝ → P, (∀ t ∈ Icc (0:ℝ) 1, w t ∈ U ∧ 0 < (w t).1 ∧ 0 < (w t).2 ∧
    ∃ r : ℝ, HasDerivAt w (r • field f (w t)) t) → L (w 0) = L (w 1)

variable {f L : P → ℝ} {U : Set P} {s : ℝ} {a : ℝ → ℝ} {α : Type*} {C : Labels α}

private theorem solve_exit (hf : AnalyticAt ℝ f (s,0)) (hp : 0 < f (s,0)) (hs : 0 < s)
    (ha : AnalyticAt ℝ a 0) (hz : a 0 = s) (hu : U ∈ 𝓝 (s,0)) :
    ∃ z : P → ℝ, AnalyticAt ℝ z 0 ∧ (∀ᶠ y in 𝓝 (0:ℝ), z (y,0) = 0) ∧
      ∀ᶠ p in 𝓝 (0:P), let w := fun t => (a p.1+t,p.1 * exp (z (p.1,t)))
        w p.2 ∈ U ∧ 0 < (w p.2).1 ∧ ∃ r : ℝ, HasDerivAt w (r • field f (w p.2)) p.2 := by
  let v (p : ℝ × P) : P := (a p.1+p.2.1,p.1 * exp p.2.2)
  have hv : AnalyticAt ℝ v 0 :=
    ((ha.comp_of_eq analyticAt_fst rfl).add (analyticAt_fst.comp analyticAt_snd)).prod
      (analyticAt_fst.fun_mul (analyticAt_snd.comp analyticAt_snd).rexp)
  have h₀ : v 0 = (s,0) := by simp [v,hz]
  let r (p : ℝ × P) := (v p).1 * f (v p)
  have hr : AnalyticAt ℝ r 0 := (analyticAt_fst.comp hv).fun_mul (hf.comp_of_eq hv h₀)
  have hn : r 0 ≠ 0 := by unfold r; rw [h₀]; exact (mul_pos hs hp).ne'
  obtain ⟨z,hz',he,hd⟩ := Foliate.Circuit.Edge.solve (a := fun p => -(r p)⁻¹) (hr.inv hn).neg
  let D (p : P) := (p.1,p.2,z p)
  have hD : AnalyticAt ℝ D 0 := analyticAt_fst.prod (analyticAt_snd.prod hz')
  have hD₀ : D 0 = 0 := Prod.ext rfl (Prod.ext rfl he.self_of_nhds)
  have ht : Tendsto D (𝓝 0) (𝓝 0) := by simpa only [hD₀] using hD.continuousAt.tendsto
  have ht' : Tendsto v (𝓝 0) (𝓝 (s,0)) := by simpa only [h₀] using hv.continuousAt.tendsto
  have hx : ∀ᶠ p in 𝓝 ((s,0):P), 0 < p.1 :=
    continuousAt_fst.tendsto.eventually (lt_mem_nhds hs)
  refine ⟨z,hz',he,?_⟩
  filter_upwards [hd,ht.eventually (hr.continuousAt.eventually_ne hn),
    (ht'.comp ht) hu,(ht'.comp ht).eventually hx] with p hp' hn' hu' hx'
  refine ⟨hu',hx',(r (D p))⁻¹,?_⟩
  have ht₁ := ((hasDerivAt_id' p.2).const_add (a p.1)).prodMk (hp'.exp.const_mul p.1)
  convert! ht₁ using 1
  apply Prod.ext
  · exact inv_mul_cancel₀ hn'
  change (r (D p))⁻¹ * -(p.1 * exp (z p)) = p.1 * (exp (z p) * -(r (D p))⁻¹)
  ring

theorem exit_section (hc : Admissible C) (hl : Constant f L U)
    (hf : AnalyticAt ℝ f (s,0)) (hp : 0 < f (s,0)) (hs : 0 < s)
    (ha : AnalyticAt ℝ a 0) (hz : a 0 = s) (hu : U ∈ 𝓝 (s,0)) :
    C.tag (fun y => L (a y,y)) = C.tag (fun y => L (s,y)) := by
  obtain ⟨z,hz',he,hd⟩ := solve_exit hf hp hs ha hz hu
  let δ (y : ℝ) := s - a y
  have hδ : AnalyticAt ℝ δ 0 := analyticAt_const.sub ha
  have h₀ : δ 0 = 0 := sub_eq_zero.mpr hz.symm
  let u (y : ℝ) := exp (z (y,δ y))
  have hu' : AnalyticAt ℝ u 0 :=
    (hz'.comp_of_eq (analyticAt_id.prod hδ) (Prod.ext rfl h₀)).rexp
  have hu₀ : u 0 = 1 := by simp [u,h₀,he.self_of_nhds]
  let b (y : ℝ) := y * u y
  have hb : AnalyticAt ℝ b 0 := analyticAt_id.fun_mul hu'
  have hb' : 0 < deriv b 0 := by
    unfold b
    rw [((hasDerivAt_id' (0:ℝ)).fun_mul hu'.differentiableAt.hasDerivAt).deriv,hu₀]
    norm_num
  refine Eq.trans ?_ (hc.analytic (fun y => L (s,y)) hb (zero_mul _) hb')
  apply hc.congr
  obtain ⟨ε,hε,hsmall⟩ := Metric.eventually_nhds_iff.mp hd
  have ht : Tendsto (fun y => (y,δ y)) (𝓝[>] 0) (𝓝 (0:P)) := by
    have hh : Tendsto δ (𝓝 0) (𝓝 0) := by simpa only [h₀] using hδ.continuousAt.tendsto
    exact (tendsto_id.prodMk_nhds hh).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    ht.eventually (Metric.ball_mem_nhds 0 hε)] with y hy hy₀ hy'
  let w (t : ℝ) := (a y+t,y*exp (z (y,t)))
  have hw : L (w (0 * δ y)) = L (w (1 * δ y)) := by
    apply hl (fun t => w (t * δ y))
    intro t ht'
    have hmem : dist ((y,t * δ y):P) 0 < ε := by
      rw [dist_zero_right,Prod.norm_def,max_lt_iff] at hy'
      rw [dist_zero_right,Prod.norm_def,max_lt_iff]
      refine ⟨hy'.1,?_⟩
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_eq_abs,abs_of_nonneg ht'.1]; exact ht'.2)).trans_lt hy'.2
    obtain ⟨hm,hp',r,hr⟩ := hsmall hmem
    refine ⟨hm,hp',mul_pos hy (exp_pos _),δ y * r,?_⟩
    have hcomp := hr.scomp t ((hasDerivAt_id' t).mul_const (δ y))
    rw [one_mul,smul_smul] at hcomp
    exact hcomp
  simpa [w,b,u,hy₀,δ] using hw

end Plane.Weak
