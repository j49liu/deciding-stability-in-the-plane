import Plane.DepartureNullcline
import Plane.DeparturePositive
import Plane.ReturnStrip

/-!
# The analytic departure test given a nullcline

Extract the two continuous transverse difference quotients from strict
differentiability, and the finite order on the nullcline from analytic
factorization. The input nullcline is only required to be analytic near
zero. Its extension outside the neighborhood is irrelevant.
-/

noncomputable section
namespace Plane.Departure
open Complex Filter Topology

variable {u : ℂ → ℝ} {ψ : ℝ → ℝ} {F : ℂ → ℂ} {p : ℂ → ℝ}

def graph (ψ : ℝ → ℝ) (x : ℝ) : ℂ := ⟨x,ψ x⟩

theorem graph_analytic (hψ : AnalyticAt ℝ ψ 0) : AnalyticAt ℝ (graph ψ) 0 := by
  have h : AnalyticAt ℝ (fun x : ℝ => (x:ℂ)) 0 := ofRealCLM.analyticAt _
  have hi : AnalyticAt ℝ (fun x : ℝ => (ψ x : ℂ)) 0 :=
    (ofRealCLM.analyticAt _).comp hψ
  have hh : graph ψ = fun x : ℝ => (x:ℂ) + (ψ x:ℂ) * I := by
    funext x
    exact (re_add_im (graph ψ x)).symm
  rw [hh]
  exact h.add (hi.mul analyticAt_const)

theorem transverse (hu : AnalyticAt ℝ u 0)
    (hψ : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) :
    ∃ A : ℂ → ℝ, ContinuousAt A 0 ∧ A 0 = fderiv ℝ u 0 I ∧
      ∀ z, u z = u (graph ψ z.re) + (z.im-ψ z.re) * A z := by
  let D := fderiv ℝ u 0
  let w (z : ℂ) := z.im - ψ z.re
  let a (z : ℂ) := graph ψ z.re
  let A (z : ℂ) := if w z = 0 then D I else (u z-u (a z))/w z
  have hw (z : ℂ) : z - a z = w z • I := by
    apply Complex.ext <;> simp [a,graph,w,Complex.real_smul]
  have h0 : w 0 = 0 := by simp [w,hz]
  refine ⟨A,?_,by simp [A,h0,D],?_⟩
  · have ha : Tendsto a (𝓝 0) (𝓝 0) := by
      have hg := (graph_analytic hψ).continuousAt.tendsto
      have hgz : graph ψ 0 = 0 := Complex.ext rfl hz
      rw [hgz] at hg
      exact hg.comp (show Tendsto re (𝓝 (0:ℂ)) (𝓝 0) from continuous_re.continuousAt)
    have hp := (show Tendsto id (𝓝 (0:ℂ)) (𝓝 0) from tendsto_id).prodMk_nhds ha
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hp.eventually (hu.hasStrictFDerivAt.isLittleO.bound (half_pos hε))]
      with z he
    rw [Real.dist_eq,show A 0 = D I by simp [A,h0]]
    by_cases hh : w z = 0
    · simp [A,hh,hε]
    change ‖u z - u (a z) - D (z-a z)‖ ≤ ε/2 * ‖z-a z‖ at he
    rw [hw,map_smul,smul_eq_mul,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,norm_I,mul_one] at he
    unfold A
    rw [ite_eq_right hh,div_sub' hh,abs_div,div_lt_iff₀ (abs_pos.mpr hh)]
    exact he.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (abs_pos.mpr hh))
  · intro z
    change u z = u (a z) + w z * A z
    by_cases h : w z = 0
    · have he := hw z
      rw [h,zero_smul] at he
      rw [h,zero_mul,add_zero]
      exact congrArg u (sub_eq_zero.mp he)
    unfold A
    rw [ite_eq_right h,mul_div_cancel₀ _ h,add_sub_cancel]


private theorem extend (h : AnalyticAt ℝ ψ 0) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ψ =ᶠ[𝓝 0] r := by
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp h.eventually_continuousAt
  let f (x : ℝ) := min (δ/2) (max (-(δ/2)) x)
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨ψ ∘ f,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro x
    have hh : dist (f x) 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_lt]
      exact ⟨lt_min (by linarith) ((show -δ < -(δ/2) by linarith).trans_le (le_max_left ..)),
        (min_le_left ..).trans_lt (half_lt_self hδ)⟩
    exact (hs hh).comp hf.continuousAt
  · filter_upwards [lt_mem_nhds (neg_neg_of_pos (half_pos hδ)),
      gt_mem_nhds (half_pos hδ)] with t ht hu
    simp [f,max_eq_right ht.le,min_eq_right hu.le]

theorem finite_order (hp : AnalyticAt ℝ p 0)
    (h0 : p 0 = 0) (hψ : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = 0)
    (h : ¬ ∀ᶠ x in 𝓝 0, p (graph ψ x) = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : ℝ → ℝ, ContinuousAt c 0 ∧ c 0 ≠ 0 ∧
      ∀ᶠ x in 𝓝 0, p (graph ψ x) = x^m * c x := by
  have hgz : graph ψ 0 = 0 := Complex.ext rfl hψ0
  have hpg : AnalyticAt ℝ p (graph ψ 0) := by rwa [hgz]
  have han := hpg.comp (graph_analytic hψ)
  obtain ⟨m,c,hc,hc0,he⟩ := han.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  have h' : ∀ᶠ x in 𝓝 0, p (graph ψ x) = x^m * c x := by simpa using he
  refine ⟨m,Nat.pos_of_ne_zero ?_,c,hc.continuousAt,hc0,h'⟩
  intro hz
  simpa [hgz,h0,hz,Ne.symm hc0] using h'.self_of_nhds

private theorem along_axis (hp : AnalyticAt ℝ p 0) (h0 : p 0 = 0)
    (hψ : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = 0) (hψc : Continuous ψ)
    (hf : LocallyLipschitz F) (hz : F 0 = 0)
    (hP : ∀ᶠ z in 𝓝 0, (F z).re = z.re * p z)
    (hQ : AnalyticAt ℝ (fun z => (F z).im) 0)
    (hβ : fderiv ℝ (fun z => (F z).im) 0 I ≠ 0)
    (hgraph : ∀ᶠ x in 𝓝 0, (F (graph ψ x)).im = 0)
    (hiso : ∀ᶠ z in 𝓝 0, F z = 0 → z = 0) :
    Leaves F ↔ ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < p (graph ψ x) := by
  have hgz : graph ψ 0 = 0 := Complex.ext rfl hψ0
  have hg : Tendsto (graph ψ) (𝓝 0) (𝓝 0) := by
    simpa [hgz] using (graph_analytic hψ).continuousAt.tendsto
  have hne : ¬ ∀ᶠ x in 𝓝 0, p (graph ψ x) = 0 := by
    intro h
    have ht := (((hg.eventually (hP.and hiso)).and hgraph).and h).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨x,⟨⟨⟨hP',hi⟩,hQ'⟩,hp'⟩,hx⟩ := (ht.and
      (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin)).exists
    have hzero := hi (Complex.ext (by rw [hP',hp',mul_zero]; rfl) hQ')
    exact hx.ne' (congrArg Complex.re hzero)
  obtain ⟨m,hm,c,hc,hc0,he⟩ := finite_order hp h0 hψ hψ0 hne
  obtain ⟨A,hA,_,ha⟩ := transverse hp hψ hψ0
  obtain ⟨U,hU,hU0,hu⟩ := transverse hQ hψ hψ0
  have hx : Tendsto re (𝓝 (0:ℂ)) (𝓝 0) := continuous_re.continuousAt
  have hh : ∀ᶠ z in 𝓝 0, p z = z.re^m*c z.re + (z.im-ψ z.re)*A z := by
    filter_upwards [hx.eventually he] with z hz'
    exact (ha z).trans (by rw [hz'])
  have hu' : ∀ᶠ z in 𝓝 0, (F z).im = (z.im-ψ z.re)*U z := by
    filter_upwards [hx.eventually hgraph] with z hz'
    exact (hu z).trans (by rw [hz',zero_add])
  have hψ' := hψ.eventually_analyticAt.mono (fun _ hh => hh.differentiableAt.hasDerivAt)
  have hb : U 0 ≠ 0 := by rwa [hU0]

  have hs : (∀ᶠ x in 𝓝[>] (0:ℝ), 0 < p (graph ψ x)) ↔ 0 < c 0 := by
    constructor
    · intro h
      by_contra! hn
      have ht := (he.and (hc.eventually (gt_mem_nhds (hn.lt_of_ne hc0)))).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      obtain ⟨x,⟨he',hc'⟩,hs',hx'⟩ := (ht.and (h.and
        (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin))).exists
      rw [he'] at hs'
      exact hs'.not_ge (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx'.le _) (le_of_lt hc'))
    · intro h
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [he,hc.eventually (lt_mem_nhds h)] with x he' hc'
      intro hx'
      rw [he']
      exact mul_pos (pow_pos hx' _) hc'
  rw [hs]
  constructor
  · rintro ⟨γ,hγ,hγ'⟩
    have hxr := hx.comp hγ
    have hy : Tendsto (im ∘ γ) atBot (𝓝 0) := continuous_im.continuousAt.tendsto.comp hγ
    have hψt : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa [hψ0] using hψ.continuousAt.tendsto
    have hpt : Tendsto (p ∘ γ) atBot (𝓝 0) := by
      simpa [h0] using hp.continuousAt.tendsto.comp hγ
    refine Plane.Return.Sector.departure_sign hm hb hc0 hxr hy hψt hpt
      (hU.tendsto.comp hγ) (hA.tendsto.comp hγ) (hc.tendsto.comp hxr)
      (hψ.deriv.continuousAt.tendsto.comp hxr) ?_ ?_ (hxr.eventually hψ') (hγ.eventually hh)
    · filter_upwards [eventually_le_atBot (0:ℝ),hγ.eventually hP] with t ht hPt
      exact ⟨(hγ' t ht).2,by
        simpa [hPt] using! reCLM.hasFDerivAt.comp_hasDerivAt t (hγ' t ht).1⟩
    · filter_upwards [eventually_le_atBot (0:ℝ),hγ.eventually hu'] with t ht hQt
      simpa [hQt] using! imCLM.hasFDerivAt.comp_hasDerivAt t (hγ' t ht).1
  · intro h
    exact Nullcline.departure hf hz hm hψc hψ0 hψ' hA hU hp.continuousAt hc
      hψ.deriv.continuousAt h0 hb h hP hu' hh

theorem zero_iff (hp : AnalyticAt ℝ p 0) (h0 : p 0 = 0)
    (hψ : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = 0)
    (hf : LocallyLipschitz F) (hz : F 0 = 0)
    (hP : ∀ᶠ z in 𝓝 0, (F z).re = z.re * p z)
    (hQ : AnalyticAt ℝ (fun z => (F z).im) 0)
    (hβ : fderiv ℝ (fun z => (F z).im) 0 I ≠ 0)
    (hgraph : ∀ᶠ x in 𝓝 0, (F (graph ψ x)).im = 0)
    (hiso : ∀ᶠ z in 𝓝 0, F z = 0 → z = 0) :
    Leaves F ↔ ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < p (graph ψ x) := by
  obtain ⟨r,hr,hr'⟩ := extend hψ
  have he : graph ψ =ᶠ[𝓝 (0:ℝ)] graph r := by
    filter_upwards [hr'] with x hx
    exact Complex.ext rfl hx
  have hg : ∀ᶠ x in 𝓝 0, (F (graph r x)).im = 0 := by
    filter_upwards [hgraph,he] with x hx he' using he' ▸ hx
  rw [along_axis hp h0 (hψ.congr hr') (hr'.self_of_nhds.symm.trans hψ0) hr hf hz hP hQ hβ hg hiso]
  exact eventually_congr ((he.filter_mono nhdsWithin_le_nhds).mono fun _ h => by rw [h])


private theorem negative (hP : ∀ᶠ z in 𝓝 0, (F z).re = z.re * p z)
    (hp : ContinuousAt p 0) (hn : p 0 < 0) : ¬ Leaves F := by
  rintro ⟨γ,hγ,hd⟩
  have hx : Tendsto (re ∘ γ) atBot (𝓝 0) := continuous_re.continuousAt.tendsto.comp hγ
  have he : ∀ᶠ t in atBot, 0 < (γ t).re ∧ HasDerivAt (re ∘ γ) ((γ t).re*p (γ t)) t := by
    filter_upwards [eventually_le_atBot (0:ℝ),hγ.eventually hP] with t ht hPt
    exact ⟨(hd t ht).2,by
      simpa [hPt] using! reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht).1⟩
  exact Plane.Return.Sector.no_negative_tail (p := p ∘ γ) hx he
    ((hp.tendsto.comp hγ).eventually (gt_mem_nhds hn) |>.mono fun _ ht => le_of_lt ht)

theorem Leaves.transfer {G : ℂ → ℂ} (h : Leaves F) (he : F =ᶠ[𝓝 0] G) : Leaves G := by
  obtain ⟨γ,hγ,hd⟩ := h
  obtain ⟨T,hT⟩ := eventually_atBot.mp
    ((hγ.eventually he).and (eventually_le_atBot (0:ℝ)))
  refine ⟨fun t => γ (t+T),hγ.comp (tendsto_atBot_add_const_right _ _ tendsto_id),?_⟩
  intro t ht
  obtain ⟨he',ht'⟩ := hT (t+T) (add_le_of_nonpos_left ht)
  refine ⟨?_,(hd _ ht').2⟩
  rw [← he']
  simpa [Function.comp_def] using (hd _ ht').1.scomp t ((hasDerivAt_id' t).add_const T)

/-- The first part of the singular departure lemma, with the analytic
nullcline supplied only in the case p(0)=0. No continuation or regularity
is required outside a neighborhood of the singularity. -/
theorem departure_iff (hF : AnalyticAt ℝ F 0) (hp : AnalyticAt ℝ p 0)
    (hz : F 0 = 0) (hP : ∀ᶠ z in 𝓝 0, (F z).re = z.re * p z)
    (hiso : ∀ᶠ z in 𝓝 0, F z = 0 → z = 0)
    (hβ : p 0 = 0 → fderiv ℝ (fun z => (F z).im) 0 I ≠ 0)
    (hψ : p 0 = 0 → AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ x in 𝓝 0, (F (graph ψ x)).im = 0) :
    Leaves F ↔ 0 < p 0 ∨ (p 0 = 0 ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < p (graph ψ x)) := by
  obtain ⟨K,s,hs,hL⟩ := hF.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨G,hG,he⟩ := hL.extend_finite_dimension
  have he' : F =ᶠ[𝓝 0] G := (eventually_mem_set.mpr hs).mono fun _ hx => he hx
  have hz' : G 0 = 0 := he'.self_of_nhds.symm.trans hz
  have hP' : ∀ᶠ z in 𝓝 0, (G z).re = z.re * p z := by
    filter_upwards [he',hP] with z hh hh' using hh ▸ hh'
  have hQ : AnalyticAt ℝ (fun z => (G z).im) 0 :=
    (imCLM.analyticAt _).comp (hF.congr he')
  rw [show Leaves F ↔ Leaves G from ⟨fun h => h.transfer he',fun h => h.transfer he'.symm⟩]
  rcases lt_trichotomy (p 0) 0 with hn|hn|hn
  · simp [negative hP' hp.continuousAt hn,hn.not_gt,hn.ne]
  · obtain ⟨ha,h0,hg⟩ := hψ hn
    have hgz : graph ψ 0 = 0 := Complex.ext rfl h0
    have ht : Tendsto (graph ψ) (𝓝 0) (𝓝 0) := by
      simpa [hgz] using (graph_analytic ha).continuousAt.tendsto
    have hg' : ∀ᶠ x in 𝓝 0, (G (graph ψ x)).im = 0 := by
      filter_upwards [ht.eventually he',hg] with x hh hh' using hh ▸ hh'
    have hi : ∀ᶠ z in 𝓝 0, G z = 0 → z = 0 := by
      filter_upwards [he',hiso] with z hh hh' using hh ▸ hh'
    have heq : (fun z => (F z).im) =ᶠ[𝓝 0] (fun z => (G z).im) :=
      he'.mono fun _ h => congrArg im h
    have hb := hβ hn
    rw [heq.fderiv_eq (𝕜 := ℝ)] at hb
    simpa [hn] using zero_iff hp hn ha h0 hG.locallyLipschitz hz' hP' hQ hb hg' hi
  · exact iff_of_true (positive hG.locallyLipschitz hz' hP' hp.continuousAt hn
      hQ.differentiableAt) (Or.inl hn)

end Plane.Departure
