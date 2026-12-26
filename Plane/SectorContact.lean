import Plane.FlowDerivative
import Plane.LoopRaysSign

/-! # Tangency and transverse coordinates on analytic arms -/

noncomputable section
namespace Plane.Sector
open Complex Filter Topology Set
open scoped ComplexConjugate

def alongCLM (v : ℂ) : ℂ →L[ℝ] ℝ :=
  reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj v))

def normalCLM (v : ℂ) : ℂ →L[ℝ] ℝ :=
  imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj v))

theorem normal_det (v w : ℂ) :
    normalCLM v w = v.re * w.im - v.im * w.re := by
  change (conj v * w).im = _
  rw [mul_im,conj_re,conj_im,neg_mul,sub_eq_add_neg]

private theorem along_self (v : ℂ) : alongCLM v v = normSq v := by
  change (conj v * v).re = _
  rw [mul_comm,mul_conj,ofReal_re]

private theorem normal_self (v : ℂ) : normalCLM v v = 0 := by
  rw [normal_det,mul_comm,sub_self]

private theorem coords_eq {v z w : ℂ} (hv : v ≠ 0)
    (ha : alongCLM v z = alongCLM v w) (hn : normalCLM v z = normalCLM v w) :
    z = w :=
  mul_left_cancel₀ (show conj v ≠ 0 by simpa) (Complex.ext ha hn)

variable {γ : ℝ → ℂ} {B : ℂ → ℂ} {s : ℝ}

/-- The signed area of the tangent and the vector field. -/
def contact (γ : ℝ → ℂ) (B : ℂ → ℂ) (s : ℝ) : ℝ := normalCLM (deriv γ s) (B (γ s))

theorem contact_analytic (ha : AnalyticAt ℝ γ 0) (hz : γ 0 = 0) (hB : AnalyticAt ℝ B 0) :
    AnalyticAt ℝ (contact γ B) 0 := by
  have hg := hB.comp_of_eq ha hz
  have hr := (reCLM.analyticAt _).comp ha.deriv
  have hi := (imCLM.analyticAt _).comp ha.deriv
  unfold contact
  simp only [normal_det]
  exact (hr.mul ((imCLM.analyticAt _).comp hg)).sub (hi.mul ((reCLM.analyticAt _).comp hg))

theorem contact_sign (ha : AnalyticAt ℝ γ 0) (hz : γ 0 = 0) (hB : AnalyticAt ℝ B 0) :
    (∀ᶠ s in 𝓝 (0:ℝ), contact γ B s = 0) ∨
    (∀ᶠ s in 𝓝[>] (0:ℝ), 0 < contact γ B s) ∨
    (∀ᶠ s in 𝓝[>] (0:ℝ), contact γ B s < 0) := by
  have h : AnalyticAt ℝ (fun z : ℂ => contact γ B z.re) 0 :=
    (show AnalyticAt ℝ (contact γ B) (reCLM 0) from contact_analytic ha hz hB).comp
      (reCLM.analyticAt 0)
  rcases Transverse.sign_cases h with he|⟨r,hr,he|he⟩
  · exact .inl he
  · right; left
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht using he _ ht
  right; right
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht using he _ ht

/-- An analytic branch may have a singular parameter at the origin. -/
theorem branch_regular (ha : AnalyticAt ℝ γ 0) (hz : γ 0 = 0)
    (hn : ¬ γ =ᶠ[𝓝 0] 0) : ∀ᶠ s in 𝓝[>] (0:ℝ), deriv γ s ≠ 0 := by
  rcases ha.deriv.eventually_eq_or_eventually_ne (analyticAt_const (v := (0:ℂ))) with h|h
  · obtain ⟨r,hr,hg⟩ := Metric.eventually_nhds_iff.mp (ha.eventually_analyticAt.and h)
    apply False.elim
    apply hn
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
    exact (Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball _ _).isPreconnected
      (fun x hx => (hg hx).1.differentiableAt.differentiableWithinAt)
      (fun x hx => (hg hx).2) ht (Metric.mem_ball_self hr)).trans hz
  exact h.filter_mono (nhdsWithin_mono _ fun _ ht => (mem_Ioi.mp ht).ne')

/-- Invert the scalar projection on the tangent line. The normal
function has the signed area as its derivative in every direction. -/
theorem branch_coordinates (ha : AnalyticAt ℝ γ s) (hv : deriv γ s ≠ 0) :
    ∃ q H : ℂ → ℝ, AnalyticAt ℝ q (γ s) ∧ AnalyticAt ℝ H (γ s) ∧
      q (γ s) = s ∧ (∀ᶠ t in 𝓝 s, q (γ t) = t) ∧
      (∀ᶠ z in 𝓝 (γ s), H z = 0 ↔ z = γ (q z)) ∧
      fderiv ℝ H (γ s) = normalCLM (deriv γ s) := by
  let A := alongCLM (deriv γ s)
  let N := normalCLM (deriv γ s)
  let g := A ∘ γ
  have hg : AnalyticAt ℝ g s := (A.analyticAt _).comp ha
  have hd : deriv g s ≠ 0 := by
    rw [(A.hasFDerivAt.comp_hasDerivAt _ ha.differentiableAt.hasDerivAt).deriv]
    exact (along_self _).trans_ne (normSq_pos.mpr hv).ne'
  let p := hg.hasStrictDerivAt.localInverse _ _ _ hd
  let q := p ∘ A
  let H := fun z => N z - N (γ (q z))
  have hq : AnalyticAt ℝ q (γ s) := (hg.analyticAt_localInverse hd).comp_of_eq
    (A.analyticAt _) rfl
  have ht : ∀ᶠ t in 𝓝 s, q (γ t) = t := hg.hasStrictDerivAt.eventually_left_inverse hd
  have hq0 := ht.self_of_nhds
  have hH : AnalyticAt ℝ H (γ s) :=
    (N.analyticAt _).sub ((N.analyticAt _).comp (ha.comp_of_eq hq hq0))
  refine ⟨q,H,hq,hH,hq0,ht,?_,?_⟩
  · have hr : ∀ᶠ x in 𝓝 (A (γ s)), g (p x) = x :=
      hg.hasStrictDerivAt.eventually_right_inverse hd
    filter_upwards [A.continuous.continuousAt.eventually hr] with z hz
    exact ⟨fun he => coords_eq hv hz.symm (sub_eq_zero.mp he),
      fun he => sub_eq_zero.mpr (congrArg N he)⟩
  have he : HasDerivAt (N ∘ γ) 0 (q (γ s)) := by
    rw [hq0,← normal_self (deriv γ s)]
    exact N.hasFDerivAt.comp_hasDerivAt _ ha.differentiableAt.hasDerivAt
  have hk := he.hasFDerivAt.comp (γ s) hq.differentiableAt.hasFDerivAt
  exact (N.hasFDerivAt.sub hk).fderiv.trans (by simp [N])


private theorem along_dot (v w : ℂ) :
    alongCLM v w = v.re * w.re + v.im * w.im := by
  change (conj v * w).re = _
  rw [mul_re,conj_re,conj_im,neg_mul,sub_neg_eq_add]

private theorem parallel_velocity {v w : ℂ} (hv : v ≠ 0) (h : normalCLM v w = 0) :
    (alongCLM v w / alongCLM v v) • v = w := by
  apply coords_eq hv
  · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ((along_self _).trans_ne (normSq_pos.mpr hv).ne')]
  rw [map_smul,normal_self,smul_zero,h]

private theorem along_analytic {v w : ℝ → ℂ} (hv : AnalyticAt ℝ v s)
    (hw : AnalyticAt ℝ w s) : AnalyticAt ℝ (fun t => alongCLM (v t) (w t)) s := by
  simp only [along_dot]
  exact (((reCLM.analyticAt _).comp hv).mul ((reCLM.analyticAt _).comp hw)).add
    (((imCLM.analyticAt _).comp hv).mul ((imCLM.analyticAt _).comp hw))

/-- At an ordinary parameter the tangential velocity gives a scalar
analytic ODE. Solving it produces an orbit on the branch for both signs
of time, including at stationary points. -/
theorem tangent_solution (ha : AnalyticAt ℝ γ s) (hB : AnalyticAt ℝ B (γ s))
    (hv : deriv γ s ≠ 0) (h : ∀ᶠ u in 𝓝 s, contact γ B u = 0) :
    ∃ q : ℝ → ℝ, q 0 = s ∧ ContinuousAt q 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (γ ∘ q) (B (γ (q t))) t := by
  let v (u : ℝ) := alongCLM (deriv γ u) (B (γ u)) / alongCLM (deriv γ u) (deriv γ u)
  have hvel : AnalyticAt ℝ v s :=
    (along_analytic ha.deriv (hB.comp ha)).div (along_analytic ha.deriv ha.deriv)
      ((along_self _).trans_ne (normSq_pos.mpr hv).ne')
  obtain ⟨q,hq,ε,hε,hd⟩ := (hvel.contDiffAt (n := 1)
    ).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hc := (hd 0 (by simp [hε])).continuousAt
  have ht : Tendsto q (𝓝 0) (𝓝 s) := hq ▸ hc.tendsto
  refine ⟨q,hq,hc,?_⟩
  filter_upwards [ht.eventually ha.eventually_analyticAt,
    ht.eventually (ha.deriv.continuousAt.eventually_ne hv),ht.eventually h,
    Ioo_mem_nhds (sub_lt_self (0:ℝ) hε) (lt_add_of_pos_right (0:ℝ) hε)]
    with t ht' hn he hi
  have hh : v (q t) • deriv γ (q t) = B (γ (q t)) := parallel_velocity hn he
  rw [← hh]
  exact ht'.differentiableAt.hasDerivAt.scomp t (hd _ hi)

theorem match_run {b : Evolution ℂ} (hb : b.Solves B) {x : ℂ}
    (hB : AnalyticAt ℝ B x) {y : ℝ → ℂ} (hy : y 0 = x)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt y (B (y t)) t) :
    ∀ᶠ t in 𝓝[≥] (0:ℝ), b.live x t ∧ b.run x t = y t := by
  obtain ⟨K,U,hU,hl⟩ := hB.hasStrictFDerivAt.exists_lipschitzOnWith
  have ht : Tendsto y (𝓝 0) (𝓝 x) := hy ▸ hd.self_of_nhds.continuousAt.tendsto
  have hf : Tendsto (b.run x) (𝓝 0) (𝓝 x) := by
    simpa only [b.start] using (hb x 0 le_rfl (b.initial x)).continuousAt.tendsto
  have hpair : Tendsto (fun t : ℝ => (x,t)) (𝓝 0) (𝓝 (x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), b.live x t ∧ b.run x t ∈ U ∧ y t ∈ U ∧
      HasDerivAt y (B (y t)) t :=
    (hpair.eventually (b.domain.eventually_mem (show (x,(0:ℝ)) ∈ {p : ℂ × ℝ | b.live p.1 p.2}
      from b.initial x))).and ((hf.eventually hU).and ((ht.eventually hU).and hd))
  obtain ⟨r,hr,hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (hu.filter_mono nhdsWithin_le_nhds)
  have h : EqOn (b.run x) y (Icc 0 r) := by
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => B) (s := fun _ => U)
      (fun _ _ => hl)
    · exact Evolution.continuous_run (hs (right_mem_Icc.mpr hr.le)).1
    · exact fun t ht => (hb x t ht.1 (hs (Ico_subset_Icc_self ht)).1).hasDerivWithinAt
    · exact fun _ h => (hs (Ico_subset_Icc_self h)).2.1
    · exact fun _ h => (hs h).2.2.2.continuousAt.continuousWithinAt
    · exact fun _ h => (hs (Ico_subset_Icc_self h)).2.2.2.hasDerivWithinAt
    · exact fun _ h => (hs (Ico_subset_Icc_self h)).2.2.1
    · exact (b.start x).trans hy.symm
  exact mem_nhdsGE_iff_exists_Icc_subset.mpr ⟨r,hr,fun _ ht => ⟨(hs ht).1,h ht⟩⟩


variable {b d : Evolution ℂ}

/-- The parameter remains near its initial value on the positive half. -/
def Follows (b : Evolution ℂ) (γ : ℝ → ℂ) (s : ℝ) : Prop :=
  ∃ q : ℝ → ℝ, q 0 = s ∧ ContinuousAt q 0 ∧
    ∀ᶠ t in 𝓝[≥] (0:ℝ), 0 < q t ∧ b.live (γ s) t ∧ b.run (γ s) t = γ (q t)

theorem follows_of_tangent (hb : b.Solves B) (hs : 0 < s)
    (ha : AnalyticAt ℝ γ s) (hB : AnalyticAt ℝ B (γ s)) (hv : deriv γ s ≠ 0)
    (h : ∀ᶠ u in 𝓝 s, contact γ B u = 0) : Follows b γ s := by
  obtain ⟨q,hq,hc,hd⟩ := tangent_solution ha hB hv h
  have hp := hc.eventually (lt_mem_nhds (hs.trans_eq hq.symm))
  exact ⟨q,hq,hc,(hp.filter_mono nhdsWithin_le_nhds).and
    (match_run hb hB (y := γ ∘ q) (congrArg γ hq) hd)⟩

/-- A vanishing contact germ makes every sufficiently short positive
half-branch locally invariant in both time directions. -/
theorem tangent_both (hb : b.Solves B) (hd : d.Solves (-B))
    (ha : AnalyticAt ℝ γ 0) (hz : γ 0 = 0) (hn : ¬ γ =ᶠ[𝓝 0] 0)
    (hB : AnalyticAt ℝ B 0) (h : ∀ᶠ u in 𝓝 (0:ℝ), contact γ B u = 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Follows b γ s ∧ Follows d γ s := by
  have ht : Tendsto γ (𝓝 0) (𝓝 0) := hz ▸ ha.continuousAt.tendsto
  filter_upwards [self_mem_nhdsWithin,branch_regular ha hz hn,
    ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (ht.eventually hB.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    h.eventually_nhds.filter_mono nhdsWithin_le_nhds] with s hs hv ha' hB' h'
  refine ⟨follows_of_tangent hb hs ha' hB' hv h',
    follows_of_tangent hd hs ha' hB'.neg hv ?_⟩
  filter_upwards [h'] with t he
  rw [contact,Pi.neg_apply,map_neg,show normalCLM _ _ = 0 from he,neg_zero]

/-- A defining function whose sign increases with forward time
at the crossing. The inverse parameter identifies its local zero set. -/
def Crosses (b d : Evolution ℂ) (γ : ℝ → ℂ) (s : ℝ) : Prop :=
  ∃ q H : ℂ → ℝ, AnalyticAt ℝ q (γ s) ∧ AnalyticAt ℝ H (γ s) ∧
    q (γ s) = s ∧ (∀ᶠ u in 𝓝 s, q (γ u) = u) ∧
    (∀ᶠ z in 𝓝 (γ s), H z = 0 ↔ z = γ (q z)) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < H (b.run (γ s) t) ∧ H (d.run (γ s) t) < 0

theorem transverse_crosses (hb : b.Solves B) (hd : d.Solves (-B))
    (ha : AnalyticAt ℝ γ s) (hne : contact γ B s ≠ 0) : Crosses b d γ s := by
  have hv : deriv γ s ≠ 0 := by
    intro he
    apply hne
    simp [contact,normal_det,he]
  obtain ⟨q,H,hq,hH,hq0,hq',he,hf⟩ := branch_coordinates ha hv
  let c := contact γ B s
  have hc : c ≠ 0 := hne
  have h0 : H (γ s) = 0 := he.self_of_nhds.mpr (congrArg γ hq0.symm)
  refine ⟨q,fun z => c * H z,hq,analyticAt_const.mul hH,hq0,hq',?_,?_⟩
  · filter_upwards [he] with z hz
    rw [mul_eq_zero,or_iff_right hc,hz]
  have hb' := hb (γ s) 0 le_rfl (b.initial _)
  have hd' := hd (γ s) 0 le_rfl (d.initial _)
  rw [b.start] at hb'
  rw [d.start,Pi.neg_apply] at hd'
  have h₁ : HasDerivAt (fun t => c * H (b.run (γ s) t)) (c * c) 0 := by
    have ha' : AnalyticAt ℝ H (b.run (γ s) 0) := by rwa [b.start]
    have ht := ha'.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hb'
    rw [b.start,hf] at ht
    exact ht.const_mul c
  have h₂ : HasDerivAt (fun t => -(c * H (d.run (γ s) t))) (c * c) 0 := by
    have ha' : AnalyticAt ℝ H (d.run (γ s) 0) := by rwa [d.start]
    have ht := (ha'.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd').const_mul c
    rw [d.start,hf,map_neg,mul_neg] at ht
    have hh := ht.neg
    rw [neg_neg] at hh
    exact hh
  have hp : 0 < c * c := mul_self_pos.mpr hc
  have h₁' := Transverse.transverse h₁ (by simp [b.start,h0]) hp
  have h₂' := Transverse.transverse h₂ (by simp [d.start,h0]) hp
  filter_upwards [self_mem_nhdsWithin,h₁'.filter_mono nhdsWithin_le_nhds,
    h₂'.filter_mono nhdsWithin_le_nhds] with t ht hu hw
  exact ⟨hu.2 ht,neg_pos.mp (hw.2 ht)⟩

theorem contact_alternative (hb : b.Solves B) (hd : d.Solves (-B))
    (ha : AnalyticAt ℝ γ 0) (hz : γ 0 = 0) (hn : ¬ γ =ᶠ[𝓝 0] 0)
    (hB : AnalyticAt ℝ B 0) :
    (∀ᶠ s in 𝓝[>] (0:ℝ), Follows b γ s ∧ Follows d γ s) ∨
    (∀ᶠ s in 𝓝[>] (0:ℝ), Crosses b d γ s) := by
  rcases contact_sign ha hz hB with h|h
  · exact .inl (tangent_both hb hd ha hz hn hB h)
  right
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ), contact γ B s ≠ 0 :=
    h.elim (fun hg => hg.mono fun _ ht => ht.ne') (fun hg => hg.mono fun _ ht => ht.ne)
  filter_upwards [hh,ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with s hs ha'
  exact transverse_crosses hb hd ha' hs

end Plane.Sector
