import Plane.GlobeDynamics
import Plane.GlobeData

/-!
# The sphere orientation problem with a flat Gevrey pole

The atlas consists of the two planes, identified by inversion off their
origins. AllRegular quantifies over the forward solutions on this overlap.
Completeness and uniqueness ensure that every regular initial condition
gives such a solution.
-/

noncomputable section
namespace Plane.Escape.Globe
open Evolution Filter Topology
open scoped ContDiff

variable {H : Formula} {M : ℕ}

theorem north_not_analytic (h : EscapeFamily H M) (e : ℕ) :
    ¬ AnalyticAt ℝ (north H M e) 0 := by
  rintro ⟨p,r,hp⟩
  have hb : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ Metric.eball (0:ℂ) r :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.eball_mem_nhds _ hp.r_pos)
  obtain ⟨z,hz,hne⟩ := (hb.and self_mem_nhdsWithin).exists
  have hs := hp.hasSum_iteratedFDeriv hz
  simp only [(north_regular h e).2.1,zero_apply,smul_zero,zero_add] at hs
  exact hne ((north_zero h e z).mp (hs.unique hasSum_zero))

theorem regular_iff (h : EscapeFamily H M) (e : ℕ) :
    AllRegular (south H M e) ↔ Index.Total e := by
  obtain ⟨_,_,_,_,c⟩ := charts h e
  exact c.all_iff_total h

theorem complete (h : EscapeFamily H M) :
    Index.Complete Scalar.PiTwo (fun e => AllRegular (south H M e)) ∧
      ¬ ComputablePred (fun e => AllRegular (south H M e)) := by
  have he : (fun e => AllRegular (south H M e)) = Index.Total :=
    funext fun e => propext (regular_iff h e)
  rw [he]
  exact ⟨Index.total_complete,Index.total_undecidable⟩

/-- Geometric, dynamical and effective properties of a single family. -/
structure Atlas (H : Formula) (M : ℕ) : Prop where
  original : EscapeFamily H M
  sphere : ∀ e, Sphere.Charts (south H M e)
  change : ∀ e, invField (-south H M e) = north H M e
  southern : ∀ e z, AnalyticAt ℝ (south H M e) z
  sink : ∀ e, ODE.LAS (south H M e) ∧
    HasFDerivAt (south H M e) ((-10:ℝ) • ContinuousLinearMap.id ℝ ℂ) 0
  northern : ∀ e, ContDiff ℝ ∞ (north H M e) ∧
    (∀ n, iteratedFDeriv ℝ n (north H M e) 0 = 0) ∧
    (∀ z, z ≠ 0 → AnalyticAt ℝ (north H M e) z) ∧ Pole.OnCompact (north H M e)
  nonanalytic : ∀ e, ¬ AnalyticAt ℝ (north H M e) 0
  sole_north : ∀ e z, north H M e z = 0 ↔ z = 0
  complete_north : ∀ e z, ∃ γ, γ 0 = z ∧ IsIntegralCurve γ (fun _ => north H M e)
  periodic_north : ∀ e (γ : ℝ → ℂ) (T : ℝ), 0 < T → Function.Periodic γ T →
    IsIntegralCurve γ (fun _ => north H M e) → ∀ t, γ t = 0
  flows : ∀ e, ∃ f b g a, Charts (south H M e) (north H M e) f b g a ∧
    f.Acyclic ∧ g.Acyclic ∧
    (AllRegular (south H M e) ↔ ∀ z, z ≠ 0 → g.Escapes z)
  south_data : ∀ j, Approx.Uniform (fun e p => coords (south H M e (coords.symm p)) j)
  north_data : ∀ j, Approx.Uniform (fun e p => coords (north H M e (coords.symm p)) j)
  regular : ∀ e, AllRegular (south H M e) ↔ Index.Total e
  complexity : Index.Complete Scalar.PiTwo (fun e => AllRegular (south H M e))
  undecidable : ¬ ComputablePred (fun e => AllRegular (south H M e))

theorem atlas (h : EscapeFamily H M) : Atlas H M := by
  choose f b g a c using charts h
  exact ⟨h,fun e => (c e).sphere h,north_eq H M,south_analytic h,
    fun e => ⟨(c e).realizes_south.las.mp ((c e).sink h),south_jacobian h e⟩,
    north_regular h,north_not_analytic h,north_zero h,fun e => (c e).north_complete,
    fun e => (c e).north_periodic h,fun e => ⟨f e,b e,g e,a e,c e,
      ((c e).both_acyclic h).1,((c e).both_acyclic h).2,(c e).north_iff⟩,
    south_uniform h,north_uniform h,regular_iff h,(complete h).1,(complete h).2⟩

theorem remark : ∃ H M, Atlas H M := by
  obtain ⟨H,M,h⟩ := escape_theorem
  exact ⟨H,M,atlas h⟩

end Plane.Escape.Globe
