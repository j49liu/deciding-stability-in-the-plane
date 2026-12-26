import Plane.SlitUpper
import Plane.HitAnalytic
import Plane.RotationSection
import Plane.ProbeEither

/-!
# Recognizing a center on a connected return interval

The search ranges over a dense set of radii. Analyticity is only needed
on the open interval, and no finiteness assumption on cycles is used.
-/
noncomputable section
namespace Plane.Slit
open Filter Topology Set Euler Euler.Net Scalar Numeric Probe Return

variable {f b : Evolution ℂ} {F : ℂ → ℂ} {v : ℂ} {a : ℝ} {P : ℝ → ℝ}

theorem Ray.identity_iff (s : Ray f F v P a) (hr : f.Reverses b)
    (ha : AnalyticOnNhd ℝ P (Ioo 0 a)) :
    (∀ r ∈ Ioo 0 a, P r = r) ↔ f.LS ∧ Rotation.Center f := by
  constructor
  · intro h
    constructor
    · exact s.toSection.ls_iff.mpr (s.germ.ls_iff.mpr
        (Near.often ⟨a,s.germ.radius,fun r h' => (h r h').le⟩))
    obtain ⟨δ,hδ,hh⟩ := s.first a s.germ.radius
    refine ⟨δ,hδ,fun z hz hz' => ?_⟩
    obtain ⟨t,ht,hl,r,hrr,he⟩ := hh z hz hz'
    obtain ⟨w,hw,hw',hw''⟩ := s.toSection.periodic_of_fixed (r := r) ⟨hrr,h r hrr⟩
    rw [← he] at hw' hw''
    have hsum := (f.existence z t w ht hw.le).mpr ⟨(hl _ (right_mem_Icc.mpr ht)).1,hw'⟩
    exact hr.returns_of_twice ht (lt_add_of_pos_right t hw) hsum
      (((f.evolve _ _ _ ht hw.le hsum).trans hw'').symm)
  rintro ⟨hs,δ,hδ,hp⟩
  obtain ⟨η,hη,h⟩ := (s.toSection.ls_iff.mp hs) a s.germ.radius
  let c := min a (min δ η)
  have hc : 0 < c := lt_min s.germ.radius (lt_min hδ hη)
  obtain ⟨x,hx,hx'⟩ := exists_between hc
  have he : P =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo 0 c from ⟨hx,hx'⟩)] with r hr'
    obtain ⟨hd,hη'⟩ := lt_min_iff.mp (lt_min_iff.mp hr'.2).2
    have hh := s.norm_ray r hr'.1
    exact s.toSection.fixed_of_periodic s.first_return hr'.1
      (hp _ (by rw [hh]; exact hr'.1) (by rw [hh]; exact hd)) (h r ⟨hr'.1,hη'⟩)
  exact fun _ h' => ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
    isPreconnected_Ioo (show x ∈ Ioo 0 a from ⟨hx,(lt_min_iff.mp hx').1⟩) he h'

def Inside (q : QCode) : Prop := 0 < val q ∧ val q < 1

theorem inside_pr : PrimrecPred Inside :=
  ((ltQ_pr.comp (.const (natQ 0)) .id).and
    (ltQ_pr.comp .id (.const (natQ 1)))).of_eq fun _ => by simp [ltQ_iff,Inside]

theorem dense_test (s : Ray f F v P a) :
    (∃ q : QCode, Inside q ∧ P (a*val q) ≠ a*val q) ↔ ¬ ∀ r ∈ Ioo 0 a, P r = r := by
  constructor
  · rintro ⟨q,hq,h⟩ he
    exact h (he _ ⟨mul_pos s.germ.radius hq.1,mul_lt_of_lt_one_right s.germ.radius hq.2⟩)
  intro hn
  push Not at hn
  obtain ⟨r,hr,hne⟩ := hn
  have hu : r/a ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hr.1 s.germ.radius,(div_lt_one s.germ.radius).mpr hr.2⟩
  have h : Tendsto (fun u => a*u) (𝓝 (r/a)) (𝓝 r) := by
    simpa [mul_div_cancel₀ _ s.germ.radius.ne'] using
      ((tendsto_id : Tendsto id (𝓝 (r/a)) (𝓝 (r/a))).const_mul a)
  have hm : ∀ᶠ u in 𝓝 (r/a), P (a*u) ≠ a*u :=
    h.eventually (((s.germ.cont.continuousAt (isOpen_Ioo.mem_nhds hr)).ne_iff_eventually_ne
      continuousAt_id).mp hne)
  obtain ⟨l,u,h₀,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hm.and (isOpen_Ioo.eventually_mem hu))
  obtain ⟨q,hl,hu⟩ := exists_rat_btwn (h₀.1.trans h₀.2)
  have hq := hh (show (q:ℝ) ∈ Ioo l u from ⟨hl,hu⟩)
  refine ⟨Window.ofRat q,?_⟩
  rw [Inside,← Window.coe_toRat,Window.toRat_ofRat]
  exact ⟨hq.2,hq.1⟩

end Plane.Slit
