import Plane.WeakSection

/-! # Section labels for the analytic corner chart -/
noncomputable section
namespace Plane.Weak
open Filter Topology Set
open Foliate.Circuit (Admissible Labels)

variable {k : ℕ} {γ : ℝ} {M f L : P → ℝ} {e : OpenPartialHomeomorph P P}
  {U : Set P} {α : Type*} {C : Labels α}

private theorem derivative_pos {p q : ℝ → ℝ}
    (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q (p 0))
    (hz : p 0 = 0) (hpos : ∀ x, 0 < x → 0 < p x)
    (he : q ∘ p =ᶠ[𝓝 0] id) : 0 < deriv p 0 := by
  have hd := hp.differentiableAt.hasDerivAt
  have hc := (hq.differentiableAt.hasDerivAt.comp 0 hd).deriv
  rw [he.deriv_eq,deriv_id] at hc
  have hn : deriv p 0 ≠ 0 := right_ne_zero_of_mul (hc.symm.trans_ne one_ne_zero)
  refine lt_of_le_of_ne (ge_of_tendsto hd.tendsto_slope_zero_right ?_) hn.symm
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [zero_add,hz,sub_zero,smul_eq_mul]
  exact mul_nonneg (inv_pos.mpr hx).le (hpos x hx).le

theorem Additive.entrance (h : Additive f k γ M e) (hc : Admissible C) (L : P → ℝ) :
    ∀ᶠ b in 𝓝 (0:ℝ), C.tag (fun x => L (x,b)) = C.tag (fun x => L (e.symm (x,b))) := by
  have ht : Tendsto (fun b : ℝ => ((0:ℝ),b)) (𝓝 0) (𝓝 (0:P)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually h.analytic.eventually_analyticAt,
    ht.eventually h.inverse.eventually_analyticAt,
    ht.eventually (e.open_source.eventually_mem h.source)] with b he hi hb
  let p (x : ℝ) := (e (x,b)).1
  let q (x : ℝ) := (e.symm (x,b)).1
  have hp : AnalyticAt ℝ p 0 :=
    analyticAt_fst.comp (he.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  have hz : p 0 = 0 := congrArg Prod.fst (h.first b)
  have hq : AnalyticAt ℝ q (p 0) := by
    rw [hz]
    exact analyticAt_fst.comp (hi.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  have hs : Tendsto (fun x : ℝ => (x,b)) (𝓝 0) (𝓝 (0,b)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hw : ∀ᶠ x in 𝓝 (0:ℝ), e.symm (p x,b) = (x,b) := by
    filter_upwards [hs.eventually (e.open_source.eventually_mem hb)] with x hx
    rw [show (p x,b) = e (x,b) from Prod.ext rfl (h.height (x,b)).symm,e.left_inv hx]
  have hd := derivative_pos hp hq hz (fun x => (h.positive (x,b)).mpr)
    (show q ∘ p =ᶠ[𝓝 0] id from hw.mono fun _ hx => congrArg Prod.fst hx)
  refine Eq.trans ?_ (hc.analytic (fun x => L (e.symm (x,b))) hp hz hd)
  exact hc.congr ((hw.filter_mono nhdsWithin_le_nhds).mono fun _ hx => congrArg L hx.symm)

def endCoord (e : OpenPartialHomeomorph P P) (s : ℝ) := (e (s,0)).1

theorem Additive.exit (h : Additive f k γ M e) (hc : Admissible C)
    (hf : AnalyticAt ℝ f 0) (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f (s,0))
    (hu : U ∈ 𝓝 0) (hl : Constant f L U) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), C.tag (fun y => L (e.symm (endCoord e s,y))) =
      C.tag (fun y => L (s,y)) := by
  have ht : Tendsto (fun s : ℝ => (s,(0:ℝ))) (𝓝[>] 0) (𝓝 (0:P)) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have he : Tendsto e (𝓝 0) (𝓝 0) := by
    simpa only [h.origin] using h.analytic.continuousAt.tendsto
  filter_upwards [self_mem_nhdsWithin,hp,ht.eventually hf.eventually_analyticAt,
    ht.eventually (e.open_source.eventually_mem h.source),ht.eventually (eventually_eventually_nhds.mpr hu),
    (he.comp ht).eventually h.inverse.eventually_analyticAt] with s hs hg ha hm hw hi
  let a (y : ℝ) := (e.symm (endCoord e s,y)).1
  have h₀ : (endCoord e s,0) = e (s,0) := Prod.ext rfl (h.height (s,0)).symm
  have hA : AnalyticAt ℝ a 0 :=
    analyticAt_fst.comp (hi.comp_of_eq (analyticAt_const.prod analyticAt_id) h₀)
  have hz : a 0 = s := congrArg Prod.fst ((congrArg e.symm h₀).trans (e.left_inv hm))
  refine Eq.trans ?_ (exit_section hc hl ha hg hs hA hz hw)
  apply hc.congr
  have hh : Tendsto (fun y : ℝ => (endCoord e s,y)) (𝓝[>] 0) (𝓝 (e (s,0))) := by
    rw [← h₀]
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
  filter_upwards [hh.eventually (e.open_target.eventually_mem (e.map_source hm))] with y hy
  have hv := (h.height (e.symm (endCoord e s,y))).symm.trans (congrArg Prod.snd (e.right_inv hy))
  exact congrArg L (Prod.ext rfl hv)

theorem Additive.end_tends (h : Additive f k γ M e) :
    Tendsto (fun s => pole k (endCoord e s)) (𝓝[>] 0) atTop := by
  have ha : AnalyticAt ℝ (endCoord e) 0 :=
    analyticAt_fst.comp (h.analytic.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  have hz : endCoord e 0 = 0 := congrArg Prod.fst h.origin
  have ht : Tendsto (fun s => endCoord e s ^ k) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Pi.pow_apply,hz,zero_pow h.order.ne'] using!
        ((ha.continuousAt.pow k).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_pos ((h.positive (s,0)).mpr hs) _
  exact tendsto_inv_nhdsGT_zero.comp ht

end Plane.Weak
