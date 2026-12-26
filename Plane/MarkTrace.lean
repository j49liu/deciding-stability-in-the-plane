import Plane.MarkRoute

/-!
# Recovering a named path from real resolution

Keep the original equations along a succession of point blow-ups. The
removed factor is a monomial in the exceptional coordinates times an
analytic unit. At a tip, only the first coordinate is exceptional.
-/
noncomputable section
namespace Plane.Resolve
open Euler.Net AlgebraicSeries Filter Topology
open BlowupJet (chart machine)

variable {F G N : GermMap} {a : Option Bool} {s : Bool} {c : ℝ}
  {m n e : ℕ} {A : Jet}

def Exceptional (a : Option Bool) (N F : GermMap) :=
  ∃ (r t : ℕ) (U : Pt → ℝ), (a = none → r = 0) ∧ (a ≠ some true → t = 0) ∧
    AnalyticAt ℝ U 0 ∧ U 0 ≠ 0 ∧
    ∀ᶠ z in 𝓝 (0:Pt), N z = (z 0 ^ r * z 1 ^ t * U z) • F z

theorem Exceptional.start (F : GermMap) : Exceptional none F F :=
  ⟨0,0,fun _ => 1,fun _ => rfl,fun _ => rfl,analyticAt_const,one_ne_zero,
    Eventually.of_forall fun z => by simp⟩

theorem Exceptional.step (h : Exceptional a N F) (hc : s = true → c = 0)
    (ht : ∀ᶠ z in 𝓝 (0:Pt), F (chart s c z) = z 0 ^ m • G z) :
    Exceptional (some (incident a s c)) (N ∘ chart s c) G := by
  obtain ⟨r,t,U,hr,ht',hu,hn,he⟩ := h
  have hz : chart s c 0 = 0 := by funext i; cases s <;> fin_cases i <;> simp [chart]
  have ha : AnalyticAt ℝ (chart s c) 0 := by
    apply AnalyticAt.pi
    intro k
    have h₀ := (proj 0).analyticAt (0:Pt)
    have h₁ := (proj 1).analyticAt (0:Pt)
    have hv := h₀.fun_mul (h₁.fun_add (analyticAt_const (v := c)))
    cases s <;> fin_cases k <;> first | exact h₀ | exact hv
  have hv := hu.comp_of_eq ha hz
  have hw : (U ∘ chart s c) 0 ≠ 0 := by simpa [Function.comp,hz]
  have hh := (chart_tendsto s c).eventually he
  cases s with
  | true =>
    specialize hc rfl
    subst c
    refine ⟨r+t+m,r,_,by simp,?_,hv,hw,?_⟩
    · cases a with
      | none => exact fun _ => hr rfl
      | some b => simp [incident,corner]
    filter_upwards [hh,ht] with z h₁ h₂
    rw [Function.comp_apply,h₁,h₂,smul_smul]
    congr 1
    simp [Function.comp,chart,mul_pow,pow_add]
    ring
  | false =>
    by_cases h0 : c = 0
    · subst c
      refine ⟨r+t+m,t,_,by simp,?_,hv,hw,?_⟩
      · intro hi
        apply ht'
        rintro rfl
        simp [incident,corner] at hi
      filter_upwards [hh,ht] with z h₁ h₂
      rw [Function.comp_apply,h₁,h₂,smul_smul]
      congr 1
      simp [Function.comp,chart,mul_pow,pow_add]
      ring
    have hb := (((proj 1).analyticAt (0:Pt)).fun_add (analyticAt_const (v := c))).pow t
    refine ⟨r+t+m,0,_,by simp,fun _ => rfl,hb.fun_mul hv,?_,?_⟩
    · exact mul_ne_zero (pow_ne_zero t (by simpa using h0)) hw
    filter_upwards [hh,ht] with z h₁ h₂
    rw [Function.comp_apply,h₁,h₂,smul_smul]
    congr 1
    simp [Function.comp,chart,mul_pow,pow_add]
    simp only [show (proj 1) z = z 1 from rfl]
    ring


theorem MarkedPath.zero (hp : MarkedPath n A F a) (hf : Expansion A F) : F 0 = 0 := by
  cases hp with
  | tip hm => exact (hm.graph hf).self_of_nhds.mpr hm.zero.symm
  | step hz _ _ _ _ _ => exact hz

theorem MarkedPath.found (hp : MarkedPath n A F a) (hf : Expansion A F)
    (he : Coefficients machine e A) (h : Exceptional a N F) : Route.Found N a := by
  induction hp generalizing N e with
  | tip hm =>
    obtain ⟨r,t,U,_,ht,hu,hn,he⟩ := h
    specialize ht (by decide)
    subst t
    exact ⟨[],by simp [Route.Valid],rfl,hm.tip hf hu hn (a := r) (by simpa [Route.raw] using he)⟩
  | @step n A F m a s c G hz ho hc hg ht path ih =>
    obtain ⟨t,ht'⟩ := BlowupJet.table_exists he m
    obtain ⟨w,hw⟩ := cover_exists he ht' ho s
    obtain ⟨p,_,rfl⟩ := hw.mem he ht' (hg.center.symm.trans (path.zero hg))
    exact Route.Found.step (c := p.1) hc (ih hg (program_step he ho s p.1) (h.step hc ht))

theorem found_iff (hf : Expansion A F) (hz : F 0 = 0) (hne : A ≠ 0)
    (he : Coefficients machine e A) : Route.Found F none ↔ ¬ Isolates.Isolated F := by
  obtain ⟨_,_,_,_,hp⟩ := resolve_detect hf hz hne
  exact ⟨fun h hi => h.detects ((avoids_root hz).mpr hi),
    fun hi => (hp.mpr hi).found hf he (.start F)⟩

end Plane.Resolve
