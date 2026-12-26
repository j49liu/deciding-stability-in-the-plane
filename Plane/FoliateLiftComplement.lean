import Plane.FoliateLiftCorner

/-! # Opposite signs give certificates for the negative answers -/
noncomputable section
namespace Plane.Foliate
open Euler.Net Resolve Filter Topology Departure Set
open BlowupJet (sign sign_ne second)
open Escape (coords)

variable {A : Jet} {F : Pt → Pt} {t x : ℝ} {s i : Bool} {n : ℕ}

theorem Contact.sign_iff (hc : Contact A s true n) :
    AxisSign A s x t ↔ 0 < t * x ^ n * A (idx s n) (second s) := by
  constructor
  · rintro ⟨k,hl,hp⟩
    have he : k = n := by
      rcases lt_trichotomy k n with h|h|h
      · exact ((right_ne_zero_of_mul hp.ne') (hc.low k h)).elim
      · exact h
      exact (hc.high (hl n h)).elim
    rwa [← he]
  exact fun h => ⟨n,hc.low,h⟩

theorem axis_sign_neg (hf : Expansion A F) (ha : Alone F) (hi : Inv A s)
    (hx : x ≠ 0) (ht : t ≠ 0) :
    ¬ AxisSign A s x t ↔ AxisSign A s x (-t) := by
  obtain ⟨b,n,hc⟩ := ha.contact hf s
  obtain rfl := hc.flag.mpr hi
  rw [hc.sign_iff,hc.sign_iff,neg_mul,neg_mul,neg_pos,not_lt]
  exact ⟨fun h => h.lt_of_ne (mul_ne_zero (mul_ne_zero ht (pow_ne_zero _ hx)) hc.high),le_of_lt⟩

private theorem strict_sign {g : ℝ → ℝ} (h : AnalyticAt ℝ g 0)
    (hn : ∀ᶠ x in 𝓝[>] (0:ℝ), g x ≠ 0) :
    (¬ ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < g x) ↔ ∀ᶠ x in 𝓝[>] (0:ℝ), g x < 0 := by
  constructor
  · intro hp
    have ha : AnalyticAt ℝ (fun w : ℂ => g w.re) 0 :=
      h.comp (f := (Complex.reCLM : ℂ → ℝ)) (Complex.reCLM.analyticAt 0)
    rcases Transverse.sign_cases ha with he|⟨b,hb,he⟩
    · obtain ⟨x,h₁,h₂⟩ := (hn.and (he.filter_mono nhdsWithin_le_nhds)).exists
      exact (h₁ h₂).elim
    have hl : ∀ᶠ x in 𝓝 (0:ℝ), x < b := gt_mem_nhds hb
    have hv : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 b := by
      filter_upwards [self_mem_nhdsWithin,hl.filter_mono nhdsWithin_le_nhds] with x hx hh
      exact ⟨hx,hh⟩
    rcases he with he|he
    · exact (hp (hv.mono fun _ hx => he _ hx)).elim
    exact hv.mono fun _ hx => he _ hx
  intro h₁ h₂
  obtain ⟨x,h₁,h₂⟩ := (h₁.and h₂).exists
  exact h₁.not_gt h₂

theorem graph_sign_neg (hf : Expansion A F) (ha : Alone F) (hz : F 0 = 0)
    (hy : A (0,1) 1 ≠ 0) (ht : t ≠ 0) :
    ¬ GraphSign F (sign i) t ↔ GraphSign F (sign i) (-t) := by
  let X := backward F (-1) i false
  let Q (w : ℂ) := (X w).im
  have hx : X 0 = 0 := by simp [X,backward_zero (neg_ne_zero.mpr one_ne_zero),hz]
  have hq : AnalyticAt ℝ Q 0 :=
    (Complex.imCLM.analyticAt _).comp (backward_analytic hf (-1) i false)
  have hd : fderiv ℝ Q 0 Complex.I ≠ 0 := by
    simpa [Q,X,backward_vertical hf] using hy
  have he (ψ : ℝ → ℝ) (x : ℝ) : Q (graph ψ x) = F ![sign i*x,ψ x] 1 := by
    have hv : coords (mirror i false (graph ψ x)) = ![sign i*x,ψ x] := by
      funext k
      fin_cases k <;> simp [mirror,graph,sign]
    simp [Q,X,backward_im_apply,hv,sign]
  obtain ⟨ψ,hψ,_⟩ := implicit_graph hq (by simp [Q,hx]) hd
  have hu (t : ℝ) : GraphSign F (sign i) t ↔
      ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < t * F ![sign i*x,ψ x] 0 := by
    constructor
    · rintro ⟨φ,hφ,h₀,hg,hp⟩
      have hφ' : Nullcline Q φ := ⟨hφ,h₀,by simp only [he];exact hg⟩
      have hh := nullcline_unique hq (by simp [Q,hx]) hd hφ' hψ
      filter_upwards [hp,hh.filter_mono nhdsWithin_le_nhds] with x ht hh
      rwa [← hh]
    exact fun hp => ⟨ψ,hψ.1,hψ.2.1,by simpa only [he] using hψ.2.2,hp⟩
  let v (x : ℝ) : Pt := ![sign i*x,ψ x]
  have hv : AnalyticAt ℝ v 0 := by
    apply analyticAt_pi_iff.mpr
    intro k
    fin_cases k
    · exact analyticAt_const.mul analyticAt_id
    exact hψ.1
  have hv₀ : v 0 = 0 := by funext k; fin_cases k <;> simp [v,hψ.2.1]
  have hg : AnalyticAt ℝ (fun x => t * F (v x) 0) 0 :=
    analyticAt_const.mul (((AlgebraicSeries.proj 0).analyticAt _).comp
      (hf.analytic.comp_of_eq hv hv₀))
  have hn : ∀ᶠ x in 𝓝[>] (0:ℝ), t * F (v x) 0 ≠ 0 := by
    have hv' : Tendsto v (𝓝 0) (𝓝 0) := by simpa only [hv₀] using hv.continuousAt.tendsto
    filter_upwards [(hv'.eventually ha).filter_mono nhdsWithin_le_nhds,
      hψ.2.2.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hq hp
    apply mul_ne_zero ht
    intro hh
    have hw : F (v x) = 0 := by
      funext k
      fin_cases k
      · exact hh
      exact (he ψ x).symm.trans hq
    exact mul_ne_zero (sign_ne i) (show 0 < x from hp).ne' (congrFun (hx hw) 0)
  rw [hu,hu]
  simpa only [v,neg_mul,neg_pos] using strict_sign hg hn

end Plane.Foliate
