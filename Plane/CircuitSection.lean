import Plane.CircuitSlit
import Plane.AlgebraicMonodromy
import Plane.Monodromy
import Plane.ReturnLocal

/-! # First-hit labels and analytic sections on a transverse ray -/

noncomputable section
namespace Plane.Foliate.Circuit
open Set Filter Topology Evolution Return Return.Predictor Monodromy

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {v : ℂ}

/-- Shrink the slit disk to obtain an analytic section whose return
function agrees with the first-hit label on the positive ray. -/
theorem section_exists (hz : F 0 = 0) (hl : LocallyLipschitz F) (ha : AnalyticAt ℝ F 0)
    (hm : AlgebraicSeries.Monodromic F) (hr : f.Reverses b)
    (hd : f.Solves F) (hb : b.Solves (-F)) (hv : ‖v‖ = 1)
    (hs : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < Cycle.speed F v (Slit.pt v r)) :
    ∃ (P : ℝ → ℝ) (a : ℝ) (s : AnalyticSection f P a), ContinuousOn s.time (Ioo 0 a) ∧
      (fun x => label f v (Slit.pt v x)) =ᶠ[𝓝[>] 0] P := by
  obtain ⟨d,hd',hi⟩ := hm.1
  obtain ⟨u,hu,ha'⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  obtain ⟨c,hc,hc'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hs
  let R := min d (min u c)
  have hR : 0 < R := lt_min hd' (lt_min hu hc)
  have hzero (z : ℂ) (hn : z ≠ 0) (h : ‖z‖ < R) : F z ≠ 0 :=
    hi z hn (lt_min_iff.mp h).1
  have hana (z : ℂ) (h : ‖z‖ < R) : AnalyticAt ℝ F z := by
    apply ha'
    rw [dist_zero_right]
    exact (lt_min_iff.mp (lt_min_iff.mp h).2).1
  have hpos (r : ℝ) (h : r ∈ Ioc 0 R) : 0 < Cycle.speed F v (Slit.pt v r) :=
    hc' ⟨h.1,h.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hreg : Regular F v R := fun r h => (hpos r h).ne'
  have hreg' : Regular (-F) v R := fun r h => by
    simpa only [Cycle.speed,Pi.neg_apply,neg_mul,Complex.neg_im,neg_ne_zero] using hreg r h
  have D : Disk f b F v R :=
    ⟨hr,hd,hl.continuous,ha,hzero,hv,hreg,AlgebraicSeries.absent hr hd hm.2.1⟩
  have B : Disk b f (-F) v R := ⟨hr.symm,hb,hl.continuous.neg,ha.neg,
    fun z hn h => neg_ne_zero.mpr (hzero z hn h),hv,hreg',AlgebraicSeries.absent hr.symm hb hm.2.2⟩
  obtain ⟨a,hseed⟩ := Slit.seed_exists D B hR hpos
  obtain ⟨P,S,hτ,hP,_⟩ := Monodromy.extend D B hl hz hana hpos hseed
  refine ⟨P,a,S.analyticSection hd hP,hτ.continuousOn,?_⟩
  filter_upwards [Ioo_mem_nhdsGT S.germ.radius] with x hx
  have hh := S.hits x hx
  have hfirst : First f v (Slit.pt v x) (S.time x) :=
    ⟨hh.pos,hh.live,⟨P x,hh.target,hh.hit⟩,fun t ht ⟨r,hr',he⟩ => hh.first t ht r hr' he⟩
  rw [label_first hfirst,hh.hit,norm_pt hv hh.target.le]

section Reversal

variable {E : Type*} [NormedAddCommGroup E] {u w : Evolution E}

private theorem orbit_inclusion (hr : u.Reverses w) {x : E} (hx : u.Returns x) :
    orbit u x ⊆ orbit w x := by
  intro y hy
  have hh : x ∈ orbit u y := (orbit_periodic hx hy).2.symm ▸ orbit_self u x
  obtain ⟨t,ht,hl,he⟩ := hh
  exact ⟨t,ht,by simpa only [he] using hr.forward _ _ ht hl⟩

theorem periodic_reverse (hr : u.Reverses w) {S : Set E} (hp : Periodic u S) :
    Periodic w S := by
  obtain ⟨x,hx,h,rfl⟩ := hp
  have hh := (hr.returns_iff x).mp h
  exact ⟨x,hx,hh,Subset.antisymm (orbit_inclusion hr h) (orbit_inclusion hr.symm hh)⟩

theorem noSmall_reverse {f b : Evolution E} (hr : f.Reverses b) (h : NoSmallIsolated b) :
    NoSmallIsolated f := by
  obtain ⟨ε,hε,hs⟩ := h
  refine ⟨ε,hε,?_⟩
  rintro S ⟨hp,U,ho,hu,hU⟩
  exact hs S ⟨periodic_reverse hr hp,U,ho,hu,fun _ hD => hU _ (periodic_reverse hr.symm hD)⟩

end Reversal

end Plane.Foliate.Circuit
