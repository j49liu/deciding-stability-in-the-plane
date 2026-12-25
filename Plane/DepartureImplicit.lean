import Plane.DepartureCornerIff

/-!
# Analytic nullclines and the two departure criteria

Inverting z ↦ (Re z, Q z) supplies the analytic graph and proves its
uniqueness as a germ. With this construction the departure criterion
has only the hypotheses of the resolved singularity test.
-/

noncomputable section
namespace Plane.Departure
open Complex Filter Topology

private theorem invertible (D : ℂ →L[ℝ] ℝ) (h : D I ≠ 0) :
    ∃ L : ℂ ≃L[ℝ] ℝ × ℝ, L.toContinuousLinearMap = reCLM.prod D := by
  let U (p : ℝ × ℝ) := (p.1 : ℂ) + ((p.2-D p.1)/D I) • I
  have hl : Function.LeftInverse U (reCLM.prod D) := by
    intro z
    have he : z = z.re + z.im • I := by rw [real_smul,re_add_im]
    have hd : D z = D z.re + z.im * D I := by
      conv_lhs => rw [he]
      rw [map_add,map_smul,smul_eq_mul]
    change (↑z.re:ℂ) + ((D z - D z.re)/D I) • I = z
    rw [hd,add_sub_cancel_left,mul_div_cancel_right₀ _ h]
    exact he.symm
  have hr : Function.RightInverse U (reCLM.prod D) := by
    intro v
    change ((U v).re,D (U v)) = v
    apply Prod.ext
    · simp [U,real_smul]
    · unfold U
      rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ h,add_sub_cancel]
  exact ⟨ContinuousLinearEquiv.ofBijective (reCLM.prod D)
    (LinearMap.ker_eq_bot.mpr hl.injective) (LinearMap.range_eq_top.mpr hr.surjective),
    ContinuousLinearEquiv.coe_ofBijective ..⟩

def Nullcline (Q : ℂ → ℝ) (ψ : ℝ → ℝ) :=
  AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧ ∀ᶠ x in 𝓝 0, Q (graph ψ x) = 0

theorem implicit_graph {Q : ℂ → ℝ} (hQ : AnalyticAt ℝ Q 0) (hz : Q 0 = 0)
    (hb : fderiv ℝ Q 0 I ≠ 0) :
    ∃ ψ, Nullcline Q ψ ∧ ∀ᶠ z in 𝓝 0, Q z = 0 ↔ z.im = ψ z.re := by
  obtain ⟨L,hL⟩ := invertible _ hb
  let T (z : ℂ) := (z.re,Q z)
  have ht : HasStrictFDerivAt T L.toContinuousLinearMap 0 := by
    rw [hL]
    exact reCLM.hasStrictFDerivAt.prodMk hQ.hasStrictFDerivAt
  let e := ht.toOpenPartialHomeomorph T
  have hs : (0:ℂ) ∈ e.source := ht.mem_toOpenPartialHomeomorph_source
  have he : e 0 = (0,0) := Prod.ext rfl hz
  have he' : e.symm (0,0) = 0 := by rw [← he,e.left_inv hs]
  have hA : AnalyticAt ℝ e.symm (0,0) := by
    rw [← he]
    exact e.analyticAt_symm' hs ((reCLM.analyticAt _).prod hQ) ht.hasFDerivAt.fderiv
  let ψ (x : ℝ) := (e.symm (x,0)).im
  have hp : AnalyticAt ℝ ψ 0 :=
    (imCLM.analyticAt _).comp (hA.comp (f := fun x : ℝ => (x,(0:ℝ))) (analyticAt_id.prod analyticAt_const))
  have hw : ∀ᶠ x : ℝ in 𝓝 0, graph ψ x = e.symm (x,0) ∧ Q (graph ψ x) = 0 := by
    have htarget : (0,0) ∈ e.target := he ▸ e.map_source hs
    have hcont : Tendsto (fun x : ℝ => (x,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hcont.eventually (e.open_target.eventually_mem htarget)] with x hx
    have heq : ((e.symm (x,0)).re,Q (e.symm (x,0))) = (x,0) := e.right_inv hx
    have heq' : graph ψ x = e.symm (x,0) :=
      Complex.ext (congrArg Prod.fst heq.symm) rfl
    exact ⟨heq',by rw [heq']; exact congrArg Prod.snd heq⟩
  refine ⟨ψ,⟨hp,by simp [ψ,he'],hw.mono (fun _ h => h.2)⟩,?_⟩
  have hx : Tendsto re (𝓝 (0:ℂ)) (𝓝 0) := continuous_re.continuousAt
  filter_upwards [e.open_source.eventually_mem hs,hx.eventually hw] with z hz' h
  constructor
  · intro hq
    have heq : e z = (z.re,0) := Prod.ext rfl hq
    exact congrArg im (show z = e.symm (z.re,0) by rw [← heq,e.left_inv hz'])
  · intro hy
    exact (congrArg Q (show z = graph ψ z.re from Complex.ext rfl hy)).trans h.2


theorem nullcline_unique {Q : ℂ → ℝ} (hQ : AnalyticAt ℝ Q 0) (hz : Q 0 = 0)
    (hb : fderiv ℝ Q 0 I ≠ 0) {ψ φ : ℝ → ℝ} (hψ : Nullcline Q ψ) (hφ : Nullcline Q φ) :
    ψ =ᶠ[𝓝 0] φ := by
  obtain ⟨r,_,hr⟩ := implicit_graph hQ hz hb
  have hu (p : ℝ → ℝ) (hp : Nullcline Q p) : p =ᶠ[𝓝 0] r := by
    have hg : graph p 0 = 0 := Complex.ext rfl hp.2.1
    have ht : Tendsto (graph p) (𝓝 0) (𝓝 0) := by
      simpa [hg] using (graph_analytic hp.1).continuousAt.tendsto
    filter_upwards [ht.eventually hr,hp.2.2] with x hx hx' using hx.mp hx'
  exact (hu ψ hψ).trans (hu φ hφ).symm

theorem single_iff {F : ℂ → ℂ} {p : ℂ → ℝ}
    (hF : AnalyticAt ℝ F 0) (hp : AnalyticAt ℝ p 0)
    (hz : F 0 = 0) (hP : ∀ᶠ z in 𝓝 0, (F z).re = z.re * p z)
    (hiso : ∀ᶠ z in 𝓝 0, F z = 0 → z = 0)
    (hne : p 0 ≠ 0 ∨ fderiv ℝ (fun z => (F z).im) 0 I ≠ 0) :
    Leaves F ↔ 0 < p 0 ∨ (p 0 = 0 ∧ ∃ ψ, Nullcline (fun z => (F z).im) ψ ∧
      ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < p (graph ψ x)) := by
  have hb : p 0 = 0 → fderiv ℝ (fun z => (F z).im) 0 I ≠ 0 :=
    fun h => hne.resolve_left (not_ne_iff.mpr h)
  have hQ : AnalyticAt ℝ (fun z => (F z).im) 0 := (imCLM.analyticAt _).comp hF
  by_cases h : p 0 = 0
  · obtain ⟨ψ,hψ,_⟩ := implicit_graph hQ (by simp [hz]) (hb h)
    constructor
    · intro hl
      have he := (departure_iff hF hp hz hP hiso hb (fun _ => hψ)).mp hl
      exact he.imp_right (fun hs => ⟨hs.1,ψ,hψ,hs.2⟩)
    · rintro (hpos | ⟨_,φ,hφ,hs⟩)
      · exact (hpos.ne' h).elim
      exact (departure_iff hF hp hz hP hiso hb (fun _ => hφ)).mpr (.inr ⟨h,hs⟩)
  · simpa [h] using (departure_iff (ψ := fun _ => 0) hF hp hz hP hiso hb
      (fun hh => (h hh).elim))

end Plane.Departure
