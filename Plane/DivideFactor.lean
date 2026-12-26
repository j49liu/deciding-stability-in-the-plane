import Plane.DivideAnalytic
import Plane.DividePolynomial
import Plane.DivideChart

/-!
# Removing a common real analytic curve factor

Apply preparation to a pencil of the two components and differentiate
in the pencil parameter. The resulting division decreases the order
on the chosen axis after the common parameter power of the remainder
has been removed.
-/

noncomputable section
namespace Plane.Divide
open Filter Topology Complex

variable {f g : Form}

theorem regular_factor {m : ℕ} (hf : AnalyticAt ℝ f (0,0)) (hg : AnalyticAt ℝ g (0,0))
    (hm : Regular g m) : Factored f g := by
  induction m using Nat.strong_induction_on generalizing f g with
  | h m ih =>
    have hn : ¬ (fun y : ℝ => g (0,y)) =ᶠ[𝓝 0] 0 := by
      intro he
      have hx := analyticOrderAt_eq_top (f := fun y : ℝ => g (0,y)) (z₀ := 0) |>.mpr he
      rw [hm.order hg] at hx
      exact ENat.natCast_ne_top m hx
    obtain ⟨j,c,q,u,hc,hq,hu,h₀,he,hs⟩ := analytic hf hg hn
    have hj : Regular g j := ⟨fun y => u (0,y),
      hu.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,h₀,he⟩
    have heq : j = m := by exact_mod_cast (hj.order hg).symm.trans (hm.order hg)
    subst j
    rcases polynomial hc with hz|⟨k,n,r,b,hlt,hr,hb,hb₀,hb',hrem⟩
    · refine ⟨g,q,fun _ => 1,hg,hq,analyticAt_const,?_⟩
      have ht : Tendsto Prod.fst (𝓝 ((0,0) : ℝ × ℝ)) (𝓝 0) := continuousAt_fst.tendsto
      filter_upwards [ht.eventually hz,hs] with z hz' hs'
      simp [hs',hz']
    · apply (ih n hlt hg hr ⟨b,hb,hb₀,hb'⟩).step (k := k) hm hu h₀ hq
      filter_upwards [hs,hrem] with z hz hz'
      rw [hz,hz']

theorem factor (hf : AnalyticAt ℝ f (0,0)) (hg : AnalyticAt ℝ g (0,0))
    (hn : ¬ (fun y : ℝ => g (0,y)) =ᶠ[𝓝 0] 0) : Factored f g := by
  have ha : AnalyticAt ℝ (fun y : ℝ => g (0,y)) 0 :=
    hg.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨m,u,hu,h₀,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  apply regular_factor (m := m) hf hg
  exact ⟨u,hu,h₀,by simpa only [sub_zero,smul_eq_mul] using he⟩

theorem Factored.symm (h : Factored f g) : Factored g f := by
  obtain ⟨a,p,q,ha,hp,hq,he⟩ := h
  exact ⟨a,q,p,ha,hq,hp,he.mono fun _ h => ⟨h.2.1,h.1,fun hq hp => h.2.2 hp hq⟩⟩

/-- The residual field is regular or has an isolated equilibrium at zero. -/
theorem primitive {F : ℂ → ℂ} (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : ¬ F =ᶠ[𝓝 0] 0) :
    ∃ (h : ℂ → ℝ) (G : ℂ → ℂ), AnalyticAt ℝ h 0 ∧ AnalyticAt ℝ G 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), F z = h z • G z ∧ (G z = 0 → z = 0) := by
  obtain ⟨v,hv,hl⟩ := line ha hz hn
  let f := fun z => (F (plane v z)).re
  let g := fun z => (F (plane v z)).im
  have h₁ := ha.comp_of_eq (plane_analytic v) (plane_zero v)
  have hf : AnalyticAt ℝ f (0,0) := (reCLM.analyticAt _).comp h₁
  have hg : AnalyticAt ℝ g (0,0) := (imCLM.analyticAt _).comp h₁
  have hp : Factored f g := by
    by_cases h : (fun y : ℝ => g (0,y)) =ᶠ[𝓝 0] 0
    · apply (factor hg hf ?_).symm
      intro h'
      exact hl ((h'.and h).mono fun _ ht => Complex.ext ht.1 ht.2)
    exact factor hf hg h
  obtain ⟨a,p,q,ha',hp,hq,he⟩ := hp
  let G := fun z => (p (coords v z) : ℂ) + q (coords v z) * I
  have hc := coords_analytic v
  have hp' := hp.comp_of_eq hc (coords_zero v)
  have hq' := hq.comp_of_eq hc (coords_zero v)
  refine ⟨a ∘ coords v,G,ha'.comp_of_eq hc (coords_zero v),
    ((ofRealCLM.analyticAt _).comp hp').add
      (((ofRealCLM.analyticAt _).comp hq').mul analyticAt_const),?_⟩
  have ht : Tendsto (coords v) (𝓝 0) (𝓝 (0,0)) := by simpa using hc.continuousAt.tendsto
  filter_upwards [ht.eventually he] with z hz
  obtain ⟨h₁,h₂,h₃⟩ := hz
  simp only [f,g,plane_coords hv] at h₁ h₂
  refine ⟨Complex.ext (by simpa [G] using h₁) (by simpa [G] using h₂),fun h => ?_⟩
  have hz' := h₃ (by simpa [G] using congrArg re h) (by simpa [G] using congrArg im h)
  rw [← plane_coords hv z,hz',plane_zero]

end Plane.Divide
