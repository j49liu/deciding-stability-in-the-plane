import Plane.ShearArcDefs

/-!
# Incoming arcs at a marked graph

Straightening leaves the first coordinate unchanged. The graph becomes
the horizontal axis, where a positive power of the vertical coordinate
annihilates the field. An incoming arc must eventually lie on one of
the two open sides. Division on that side changes the time orientation
by the sign of the removed power.
-/

noncomputable section
namespace Plane.Foliate
open Euler.Net AlgebraicSeries Filter Topology BlowupLift
open BlowupJet (sign)
open Escape (coords)

variable {F G : Pt → Pt} {ψ : ℝ → ℝ} {k : ℕ}

theorem shear_analytic (hp : AnalyticAt ℝ ψ 0) : AnalyticAt ℝ (shear ψ) 0 := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (proj 0).analyticAt _
  exact ((proj 1).analyticAt _).add (hp.comp_of_eq ((proj 0).analyticAt _) rfl)

theorem shear_zero (hz : ψ 0 = 0) : shear ψ 0 = 0 := by
  funext i
  fin_cases i <;> simp [shear,hz]

theorem sheared_analytic (hf : AnalyticAt ℝ F 0) (hp : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) :
    AnalyticAt ℝ (sheared F ψ) 0 := by
  have ht := hf.comp_of_eq (shear_analytic hp) (shear_zero hz)
  have hx := ((proj 0).analyticAt _).comp ht
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact hx
  exact (((proj 1).analyticAt _).comp ht).sub
    ((hp.deriv.comp_of_eq ((proj 0).analyticAt _) rfl).mul hx)

theorem sheared_reverse (F : Pt → Pt) (ψ : ℝ → ℝ) : sheared (sheared F ψ) (-ψ) = F := by
  funext z
  have he : shear ψ (shear (-ψ) z) = z := by
    funext i
    fin_cases i <;> simp [shear]
  funext i
  fin_cases i <;> simp [sheared,he,deriv.neg,show shear (-ψ) z 0 = z 0 from rfl]

private theorem analytic_complexify (hf : AnalyticAt ℝ F 0) : AnalyticAt ℝ (complexify F) 0 :=
  (coords.symm.analyticAt _).comp (hf.comp_of_eq (coords.analyticAt _) (map_zero _))

private theorem incoming_straight (hf : AnalyticAt ℝ F 0)
    (hp : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) {r : ℝ} {i j : Bool}
    (h : Incoming F r (region false i j)) : Incoming (sheared F ψ) r (region false i j) := by
  obtain ⟨z,a,ha,_,hr⟩ := h
  let w := fun y : ℂ => Complex.mk y.re (y.im - ψ y.re)
  have hw : AnalyticAt ℝ w 0 := analytic_pair (Complex.reCLM.analyticAt _)
    ((Complex.imCLM.analyticAt _).sub (hp.comp_of_eq (Complex.reCLM.analyticAt _) rfl))
  have hwz : w 0 = 0 := Complex.ext rfl (by simp [w,hz])
  have hn : ∀ᶠ t in atTop, (w (z t)).re ≠ 0 :=
    hr.mono fun _ ht => right_ne_zero_of_mul ht.2.1.ne'
  have hh : Arc (complexify (sheared F ψ)) (w ∘ z) a := by
    refine ⟨analytic_complexify (sheared_analytic hf hp hz),?_,?_⟩
    · simpa only [hwz] using hw.continuousAt.tendsto.comp ha.limit
    filter_upwards [ha.regular,ha.graph_deriv hp,hn] with t ht hd hne
    refine ⟨fun he => hne (congrArg Complex.re he),ht.2.1,ht.2.2.1,?_⟩
    have he : shear ψ (coords (w (z t))) = coords (z t) := by
      funext l
      fin_cases l
      · rfl
      exact sub_add_cancel _ _
    have he' : complexify (sheared F ψ) ((w ∘ z) t) =
        ⟨(complexify F (z t)).re,normal (complexify F) ψ (z t)⟩ := by
      change coords.symm (sheared F ψ (coords (w (z t)))) = _
      rw [sheared,he]
      rfl
    rw [he']
    have hd' := deriv_pair (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht.2.2.2) hd
    convert! hd' using 1
    apply Complex.ext <;> simp
  exact ⟨_,_,hh,hh.direction hn,hr.mono fun t ht => ⟨ht.1,ht.2.1,by simp⟩⟩

theorem incoming_straight_iff (hf : AnalyticAt ℝ F 0)
    (hp : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) (r : ℝ) (i j : Bool) :
    Incoming F r (region false i j) ↔ Incoming (sheared F ψ) r (region false i j) := by
  refine ⟨incoming_straight hf hp hz,fun h => ?_⟩
  simpa only [sheared_reverse] using incoming_straight (sheared_analytic hf hp hz)
    hp.neg (by simp [hz]) h

private theorem not_still {z : ℝ → ℂ} {a : ℝ → ℝ} {X : ℂ → ℂ} (h : Arc X z a)
    (he : ∀ᶠ t in atTop, X (z t) = 0) : False := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h.regular.and he)
  have hd (t : ℝ) (ht : T < t) : HasDerivAt z 0 t := by
    obtain ⟨⟨_,_,_,hd⟩,hz⟩ := hT t ht.le
    simpa only [hz,smul_zero] using hd
  obtain ⟨s,hs⟩ := exists_gt T
  have ha : z =ᶠ[atTop] fun _ => z s := by
    filter_upwards [eventually_gt_atTop T] with t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) ht hs
  exact (hT s hs.le).1.1 (tendsto_nhds_unique (tendsto_const_nhds (x := z s)) (h.limit.congr' ha))

private theorem incoming_power (hy : AnalyticAt ℝ (complexify G) 0) (hk : 0 < k)
    (he : ∀ᶠ z in 𝓝 (0:ℂ), complexify F z = z.im ^ k • complexify G z)
    (r : ℝ) (i j : Bool) (h : Incoming F r (region false i j)) :
    ∃ u, Incoming G (r * sign u ^ k) (region true i u) := by
  obtain ⟨z,a,ha,hd,hr⟩ := h
  have hn : ∀ᶠ t in atTop, (z t).re ≠ 0 :=
    hr.mono fun _ ht => right_ne_zero_of_mul ht.2.1.ne'
  have hu : ∃ u, ∀ᶠ t in atTop, 0 < sign u * (z t).im := by
    rcases ha.graph hn (g := fun _ => 0) analyticAt_const rfl with h|h|h
    · apply False.elim
      apply not_still ha
      filter_upwards [ha.limit.eventually he,h] with t ht ht'
      simp only [sub_zero] at ht'
      rw [ht,ht',zero_pow hk.ne',zero_smul]
    · exact ⟨false,by simpa [sign] using h⟩
    exact ⟨true,by simpa [sign] using h⟩
  obtain ⟨u,hu⟩ := hu
  refine ⟨u,z,fun t => a t * (z t).im ^ k,⟨hy,ha.limit,?_⟩,hd,?_⟩
  · filter_upwards [ha.regular,ha.limit.eventually he,hu] with t ht he hu
    have hc : ContinuousAt (fun t => (z t).im) t :=
      Complex.continuous_im.continuousAt.comp ht.2.2.2.continuousAt
    refine ⟨ht.1,mul_ne_zero ht.2.1 (pow_ne_zero _ (right_ne_zero_of_mul hu.ne')),
      ht.2.2.1.mul (hc.pow _),?_⟩
    rw [mul_smul,← he]
    exact ht.2.2.2
  filter_upwards [hr,hu] with t hr hu
  refine ⟨?_,hr.2.1,fun _ => hu⟩
  simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using mul_pos hr.1 (pow_pos hu k)

private theorem incoming_divide (hf : AnalyticAt ℝ F 0) (hg : AnalyticAt ℝ G 0)
    (hk : 0 < k) (he : ∀ᶠ z in 𝓝 (0:Pt), F z = z 1 ^ k • G z)
    (r : ℝ) (i j : Bool) :
    Incoming F r (region false i j) ↔ ∃ u, Incoming G (r * sign u ^ k) (region true i u) := by
  have ht : Tendsto coords (𝓝 (0:ℂ)) (𝓝 (0:Pt)) :=
    by simpa using coords.continuous.continuousAt.tendsto (x := (0:ℂ))
  have hu : ∀ᶠ z in 𝓝 (0:ℂ), complexify F z = z.im ^ k • complexify G z := by
    filter_upwards [ht.eventually he] with z hz
    simp only [complexify,Function.comp_apply,hz,map_smul]
    rfl
  refine ⟨incoming_power (analytic_complexify hg) hk hu r i j,?_⟩
  rintro ⟨u,z,a,ha,hd,hr⟩
  refine ⟨z,fun t => a t / (z t).im ^ k,⟨analytic_complexify hf,ha.limit,?_⟩,hd,?_⟩
  · filter_upwards [ha.regular,ha.limit.eventually hu,hr] with t ht he hs
    have hc : ContinuousAt (fun t => (z t).im) t :=
      Complex.continuous_im.continuousAt.comp ht.2.2.2.continuousAt
    have hn := pow_ne_zero k (right_ne_zero_of_mul (hs.2.2 rfl).ne')
    refine ⟨ht.1,div_ne_zero ht.2.1 hn,ht.2.2.1.div (hc.pow _) hn,?_⟩
    rw [he,← mul_smul,div_mul_cancel₀ _ hn]
    exact ht.2.2.2
  filter_upwards [hr] with t ht
  refine ⟨?_,ht.2.1,by simp⟩
  apply (mul_pos_iff_of_pos_left (pow_pos (ht.2.2 rfl) k)).mp
  have hn := pow_ne_zero k (right_ne_zero_of_mul (ht.2.2 rfl).ne')
  rw [mul_pow]
  convert ht.1 using 1
  field_simp

theorem incoming_shear (hf : AnalyticAt ℝ F 0) (hg : AnalyticAt ℝ G 0)
    (hp : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) (hk : 0 < k)
    (he : ∀ᶠ z in 𝓝 (0:Pt), sheared F ψ z = z 1 ^ k • G z)
    (r : ℝ) (i j : Bool) :
    Incoming F r (region false i j) ↔ ∃ u, Incoming G (r * sign u ^ k) (region true i u) := by
  rw [incoming_straight_iff hf hp hz]
  exact incoming_divide (sheared_analytic hf hp hz) hg hk he r i j

end Plane.Foliate
