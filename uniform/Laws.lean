import Links
import Plane.CircuitCornerDefs
import Plane.WeakLawDefs

/-!
# Labels from coded passages

A section carries the proposition that its scalar label agrees with a
fixed return germ after a finite word of changes of coordinate.
-/
noncomputable section
namespace Plane.Uniform.Coded
open Set Filter Topology Foliate.Circuit
open Hilbert16.Interior.Bridge (Code)

theorem linked_congr {f g : ℝ → ℝ} (P : ℝ → ℝ) (h : Linked f g) :
    Linked P f = Linked P g :=
  propext ⟨fun a => a.trans h,fun b => b.trans h.symm⟩

theorem linked_source {p : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hp : SourceCode (Ioo 0 a) p) (hm : StrictMonoOn p (Ioo 0 a))
    (ht : Tendsto p (𝓝[>] 0) (𝓝[>] 0)) (g : ℝ → ℝ) : Linked (g ∘ p) g := by
  obtain ⟨U,hU,hs,⟨L⟩⟩ := hp
  obtain ⟨_,_,hd⟩ := L.derivative hU
  exact Linked.of_code ha ⟨U,hU,hs,⟨L⟩⟩ hm
    (fun _ hx => (hd _ (hs hx)).continuousAt.continuousWithinAt) ht .rfl

theorem linked_analytic {p : ℝ → ℝ} (ha : AnalyticAt ℝ p 0)
    (hz : p 0 = 0) (hd : 0 < deriv p 0) (g : ℝ → ℝ) : Linked (g ∘ p) g := by
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and (ha.deriv.continuousAt.tendsto.eventually (lt_mem_nhds hd)))
  have hw := half_pos hδ
  have hs (x : ℝ) (hx : x ∈ Icc 0 (δ/2)) : AnalyticAt ℝ p x ∧ 0 < deriv p x := by
    apply hnear
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
    exact hx.2.trans_lt (half_lt_self hδ)
  have hm : StrictMonoOn p (Icc 0 (δ/2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x hx => (hs x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (hs x (interior_subset hx)).2)
  have ht : Tendsto p (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [hz] using ha.continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
    filter_upwards [Ioo_mem_nhdsGT hw] with x hx
    exact hz.symm.trans_lt (hm (left_mem_Icc.mpr hw.le) (Ioo_subset_Icc_self hx) hx.1)
  apply linked_source hw _ (hm.mono Ioo_subset_Icc_self) ht
  apply Code.compact isOpen_Ioo
  · rw [closure_Ioo hw.ne]
    exact isCompact_Icc
  rw [closure_Ioo hw.ne]
  exact fun x hx => (hs x hx).1

def labels (P : ℝ → ℝ) : Labels Prop where
  tag := Linked P
  scale g a ha := linked_congr P (linked_analytic (analyticAt_const.fun_mul analyticAt_id)
    (mul_zero a) (by simpa using ha) g)

theorem admissible (P : ℝ → ℝ) : Admissible (labels P) where
  congr h := linked_congr P (Linked.of_eventuallyEq h)
  analytic g _ ha hz hd := linked_congr P (linked_analytic ha hz hd g)

theorem dampedLaw (P : ℝ → ℝ) : DampedLaw (labels P) := by
  intro f hf
  obtain ⟨ε,hε,hs⟩ := damped_spec hf
  refine ⟨ε,hε,fun b c lam hb hc hl => ?_⟩
  obtain ⟨hg,he⟩ := hs b c lam ((abs_of_pos hb.1).trans_lt hb.2)
    ((abs_of_pos hc.1).trans_lt hc.2) hl
  refine ⟨damped f b c lam,fun L hL => (he L hL).1,fun hm ht g => ?_⟩
  have hlog : SourceCode (Ioo 0 c) (fun x => Real.log (c/x)) :=
    ((Code.const c).div Code.var (fun _ hx => hx.1.ne')).log (fun _ hx => div_pos hc.1 hx.1)
  exact linked_congr P (linked_source hc.1
    (hg.comp hlog (fun _ hx => Real.log_pos ((one_lt_div hx.1).mpr hx.2))) hm ht g)

theorem additiveLaw (P : ℝ → ℝ) : AdditiveLaw (labels P) := by
  intro M hM k hk γ
  let r := (k:ℚ)⁻¹
  have hr : 0 < r := inv_pos.mpr (by exact_mod_cast hk)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hf : AnalyticAt ℝ (residual M) 0 := (analyticAt_fst.mul hM).mul analyticAt_snd
  obtain ⟨ε,hε,N,hN,hs⟩ := decreasing_spec hf r hr
  refine ⟨ε,hε,?_⟩
  have hu := (tendsto_rpow_neg_atTop hr').abs
  have hv := (tendsto_const_nhds.div_atTop tendsto_id (a := γ) (𝕜 := ℝ)).abs
  filter_upwards [eventually_gt_atTop N,hu.eventually (gt_mem_nhds (by simpa using hε)),
    hv.eventually (gt_mem_nhds (by simpa using hε))] with q hq ha hd
  have hp := hN.trans_lt hq
  refine ⟨hp,fun b hb => ?_⟩
  obtain ⟨hc,ht⟩ := hs b _ q γ ((abs_of_pos hb.1).trans_lt hb.2) ha hq hd
  refine ⟨decreasing (residual M) r hr b (q ^ (-(r:ℝ))) q γ,?_,fun hm hl g => ?_⟩
  · intro L hL
    have he : decreasingVelocity (residual M) r (q ^ (-(r:ℝ))) q γ L =
        Weak.actionVelocity M k q γ L := by
      rw [action_velocity_eq M r hp]
      funext t y
      simp only [actionVelocity,Weak.actionVelocity,Weak.root,r,Rat.cast_inv,Rat.cast_natCast]
    rw [← he]
    exact (ht L hL).1
  have hlog : SourceCode (Ioo 0 (Weak.root k q)) (Weak.length k q) :=
    (((Code.var.pow k).inv (fun _ hx => (pow_pos hx.1 k).ne')).div (Code.const q)
      (fun _ _ => hp.ne')).log (fun _ hx => div_pos (inv_pos.mpr (pow_pos hx.1 _)) hp)
  exact linked_congr P (linked_source (Weak.root_pos k hp)
    (hc.comp hlog (fun _ hx => (Weak.ends hk hp hx).1)) hm hl g)

end Plane.Uniform.Coded

#print axioms Plane.Uniform.Coded.admissible
#print axioms Plane.Uniform.Coded.dampedLaw
#print axioms Plane.Uniform.Coded.additiveLaw
