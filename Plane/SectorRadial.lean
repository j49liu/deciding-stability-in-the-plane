import Plane.MonodromyDirection

/-!
# Radial parametrization of an analytic half-branch

The squared radius is analytic and increases strictly on a short
positive interval. Factoring out the leading power of the parameter
makes the unit direction continuous at the endpoint as well.
-/
noncomputable section
namespace Plane.Sector
open Slit Filter Topology Set NormedSpace

private theorem increasing {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < deriv f t := by
  have hn : ¬ ∀ᶠ t in 𝓝[>] (0:ℝ), deriv f t ≤ 0 := by
    intro h
    have hb := (hp.and h).and (ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds)
    obtain ⟨a,ha',he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hb
    have h₀ : 0 < a := ha'
    have hv (t : ℝ) (ht : t ∈ Icc 0 a) : AnalyticAt ℝ f t := by
      rcases ht.1.eq_or_lt with rfl|h'
      · exact ha
      · exact (he (show t ∈ Ioc 0 a from ⟨h',ht.2⟩)).2
    have hm : AntitoneOn f (Icc 0 a) :=
      antitoneOn_of_deriv_nonpos (convex_Icc ..)
        (fun t ht => (hv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (by rw [interior_Icc]; exact fun t ht => (he ⟨ht.1,ht.2.le⟩).1.2)
    have hle := hm (left_mem_Icc.mpr h₀.le) (right_mem_Icc.mpr h₀.le) h₀.le
    exact (he (right_mem_Ioc.mpr h₀)).1.1.not_ge (hle.trans_eq hz)
  have hd : AnalyticAt ℝ (fun z : ℂ => deriv f z.re) 0 :=
    (show AnalyticAt ℝ (deriv f) (Complex.reCLM 0) from ha.deriv).comp
      (Complex.reCLM.analyticAt _)
  rcases Transverse.sign_cases hd with h|⟨r,hr,h|h⟩
  · exact (hn ((h.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le)).elim
  · filter_upwards [Ioo_mem_nhdsGT hr] with t ht using h t ht
  · exfalso
    apply hn
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht using (h t ht).le

private theorem inverse {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hz : f 0 = 0)
    (hc : ContinuousOn f (Icc 0 a)) (hm : StrictMonoOn f (Icc 0 a)) :
    ∃ p : ℝ → ℝ, Continuous p ∧ (∀ r, p r ∈ Icc 0 a) ∧
      (∀ t ∈ Icc 0 a, p (f t) = t) ∧ (∀ r ∈ Icc 0 (f a), f (p r) = r) := by
  have h₀ := left_mem_Icc.mpr ha.le
  have h₁ := right_mem_Icc.mpr ha.le
  have hp : 0 ≤ f a := hz.symm.trans_le (hm.monotoneOn h₀ h₁ ha.le)
  have hb : BijOn f (Icc 0 a) (Icc 0 (f a)) := by
    refine ⟨fun t ht => ⟨hz.symm.trans_le (hm.monotoneOn h₀ ht ht.1),
      hm.monotoneOn ht h₁ ht.2⟩,hm.injOn,?_⟩
    simpa only [SurjOn,hz] using intermediate_value_Icc ha.le hc
  let e : Icc 0 a ≃ₜ Icc 0 (f a) :=
    (show Continuous (hb.equiv f) from hc.mapsToRestrict hb.mapsTo).homeoOfEquivCompactToT2
  let p := fun r => e.symm (projIcc 0 (f a) hp r)
  refine ⟨fun r => p r, continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc),
    fun r => (p r).property,?_,?_⟩
  · intro t ht
    dsimp only [p]
    rw [projIcc_of_mem _ (hb.mapsTo ht)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨t,ht⟩)
  · intro r hr
    dsimp only [p]
    rw [projIcc_of_mem _ hr]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨r,hr⟩)

variable {γ : ℝ → ℂ}

/-- A radius parametrization of a closed segment of the half-branch. -/
structure Radial (γ : ℝ → ℂ) (v : ℝ → ℂ) (a : ℝ) : Prop where
  pos : 0 < a
  origin : γ 0 = 0
  continuous : ContinuousOn v (Ici 0)
  unit : ∀ r, 0 ≤ r → ‖v r‖ = 1
  mono : StrictMonoOn (fun t => ‖γ t‖) (Icc 0 a)
  point : ∀ t ∈ Icc 0 a, γ t = pt (v ‖γ t‖) ‖γ t‖
  covers : ∀ r ∈ Icc 0 ‖γ a‖, ∃ t ∈ Icc 0 a, ‖γ t‖ = r ∧ γ t = pt (v r) r


theorem radial (ha : AnalyticAt ℝ γ 0) (hz : γ 0 = 0)
    (hn : ¬ ∀ᶠ t in 𝓝 (0:ℝ), γ t = 0) : ∃ v a, Radial γ v a := by
  obtain ⟨n,g,hg,hg₀,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have hg' := hg.continuousAt.eventually_ne hg₀
  have hsq : AnalyticAt ℝ (fun t => ‖γ t‖^2) 0 := by
    have hr := (Complex.reCLM.analyticAt _).comp ha
    have hi := (Complex.imCLM.analyticAt _).comp ha
    simp only [Complex.sq_norm,Complex.normSq_apply]
    exact (hr.mul hr).add (hi.mul hi)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < ‖γ t‖^2 := by
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
      hg'.filter_mono nhdsWithin_le_nhds] with t ht he' h
    have ht' : 0 < t := ht
    rw [he',sub_zero]
    exact pow_pos (norm_pos_iff.mpr (smul_ne_zero (pow_ne_zero _ ht'.ne') h)) _
  have hm := increasing hsq (by simp [hz]) hp
  have hb := he.and (hg'.and (hg.eventually_analyticAt.and ha.eventually_analyticAt))
  obtain ⟨a,ha',hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hm.and (hb.filter_mono nhdsWithin_le_nhds))
  have ha₀ : 0 < a := ha'
  have hd (t : ℝ) (ht : t ∈ Icc 0 a) : γ t = (t-0)^n • g t ∧ g t ≠ 0 ∧
      AnalyticAt ℝ g t ∧ AnalyticAt ℝ γ t := by
    rcases ht.1.eq_or_lt with rfl|h'
    · exact hb.self_of_nhds
    · exact (hI (show t ∈ Ioc 0 a from ⟨h',ht.2⟩)).2
  have hc : ContinuousOn γ (Icc 0 a) :=
    fun t ht => (hd t ht).2.2.2.continuousAt.continuousWithinAt
  have hs : StrictMonoOn (fun t => ‖γ t‖^2) (Icc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (hc.norm.pow 2)
    rw [interior_Icc]
    exact fun t ht => (hI ⟨ht.1,ht.2.le⟩).1
  have hmono : StrictMonoOn (fun t => ‖γ t‖) (Icc 0 a) :=
    fun _ hx _ hy hlt => (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hs hx hy hlt)
  obtain ⟨p,hp',hpI,hleft,hright⟩ := inverse ha₀ (by simp [hz]) hc.norm hmono
  let v := fun r => NormedSpace.normalize (g (p r))
  have hc' : ContinuousOn g (Icc 0 a) :=
    fun t ht => (hd t ht).2.2.1.continuousAt.continuousWithinAt
  have hdir : ContinuousOn (fun t => NormedSpace.normalize (g t)) (Icc 0 a) :=
    (hc'.norm.inv₀ (fun t ht => norm_ne_zero_iff.mpr (hd t ht).2.1)).smul hc'
  have hv : Continuous v := hdir.comp_continuous hp' hpI
  have he' (t : ℝ) (ht : t ∈ Icc 0 a) : γ t = pt (v ‖γ t‖) ‖γ t‖ := by
    rcases ht.1.eq_or_lt with rfl|h'
    · simp [hz,pt]
    have eq : v ‖γ t‖ = NormedSpace.normalize (γ t) := by
      have hj : p ‖γ t‖ = t := hleft t ht
      unfold v
      rw [hj,(hd t ht).1,sub_zero,normalize_smul_of_pos (pow_pos h' _)]
    rw [eq,pt,← Complex.real_smul,norm_smul_normalize]
  refine ⟨v,a,ha₀,hz,hv.continuousOn,fun r _ => norm_normalize (hd _ (hpI r)).2.1,
    hmono,he',fun r hr => ⟨p r,hpI r,hright r hr,?_⟩⟩
  have hr' : ‖γ (p r)‖ = r := hright r hr
  rw [he' _ (hpI r),hr']

variable {v : ℝ → ℂ} {a : ℝ}

theorem Radial.eventually_point (h : Radial γ v a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), γ t = pt (v ‖γ t‖) ‖γ t‖ := by
  filter_upwards [Icc_mem_nhdsGT h.pos] with t ht using h.point t ht

theorem Radial.eventually_covers (h : Radial γ v a) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ t ∈ Ioo 0 b, ‖γ t‖ = r ∧ γ t = pt (v r) r := by
  let c := min a b
  have hc : 0 < c := lt_min h.pos hb
  have hc' : c ∈ Icc 0 a := ⟨hc.le,min_le_left _ _⟩
  have hpos : 0 < ‖γ c‖ := by
    simpa [h.origin] using h.mono (left_mem_Icc.mpr h.pos.le) hc' hc
  filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
  have hl := h.mono.monotoneOn hc' (right_mem_Icc.mpr h.pos.le) hc'.2
  obtain ⟨t,ht,ht',he⟩ := h.covers r ⟨hr.1.le,hr.2.le.trans hl⟩
  refine ⟨t,⟨ht.1.lt_of_ne ?_, lt_of_lt_of_le ?_ (min_le_right a b)⟩,ht',he⟩
  · rintro rfl
    exact hr.1.ne' (by simpa [h.origin] using ht'.symm)
  · exact (h.mono.lt_iff_lt ht hc').mp (ht'.trans_lt hr.2)

/-- Any germ condition on the points of the positive half-branch can
equivalently be checked using radius as the parameter. -/
theorem Radial.eventually_iff (h : Radial γ v a) {P : ℂ → Prop} :
    (∀ᶠ t in 𝓝[>] (0:ℝ), P (γ t)) ↔ (∀ᶠ r in 𝓝[>] (0:ℝ), P (pt (v r) r)) := by
  constructor
  · intro hp
    obtain ⟨b,hb,hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hp
    filter_upwards [h.eventually_covers (mem_Ioi.mp hb)] with r hr
    obtain ⟨t,ht,_,he⟩ := hr
    rw [← he]
    exact hI ⟨ht.1,ht.2.le⟩
  intro hp
  obtain ⟨b,hb,hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hp
  have ha : 0 < ‖γ a‖ := by
    simpa [h.origin] using h.mono (left_mem_Icc.mpr h.pos.le) (right_mem_Icc.mpr h.pos.le) h.pos
  have hr := lt_min (mem_Ioi.mp hb) ha
  obtain ⟨u,hu,he,_⟩ := h.covers _ ⟨hr.le,min_le_right _ _⟩
  have hu' : 0 < u := hu.1.lt_of_ne fun h₀ => hr.ne' (by simpa [← h₀,h.origin] using he.symm)
  filter_upwards [Ioo_mem_nhdsGT hu'] with t ht
  have ht' : t ∈ Icc 0 a := ⟨ht.1.le,ht.2.le.trans hu.2⟩
  rw [h.point t ht']
  apply hI
  refine ⟨?_, (h.mono ht' hu ht.2).le.trans (he.trans_le (min_le_left _ _))⟩
  simpa [h.origin] using h.mono (left_mem_Icc.mpr h.pos.le) ht' ht.1

end Plane.Sector
