import Plane.BlowupLiftOrientation
import Plane.DepartureImplicit
import Plane.DepartureCornerIff

/-! # From lifted endpoints to the regular and singular branch tests -/
noncomputable section
namespace Plane.BlowupLift
open Filter Topology Set Euler.Net AlgebraicSeries
open BlowupJet (orientation sign sign_ne)

def Sector (F : ℂ → ℂ) (P : ℂ → Prop) :=
  ∃ z a, Arc F z a ∧ ∀ᶠ t in atTop, 0 < a t ∧ P (z t)

variable {F G : ℂ → ℂ} {P : ℂ → Prop} {p : Chart} {b : Bool} {m : ℕ}

theorem sector_iff (hf : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hp : ¬ P 0) :
    Sector F P ↔ ∃ γ : ℝ → ℂ, Tendsto γ atBot (𝓝 0) ∧
      ∀ t, t ≤ 0 → HasDerivAt γ ((-F) (γ t)) t ∧ P (γ t) := by
  constructor
  · rintro ⟨z,a,h,hh⟩
    obtain ⟨S,hS,hs⟩ := h.retime hz (hh.mono fun _ h => h.1)
    obtain ⟨r,hr⟩ := eventually_atTop.mp (hs.regular.and (hS.eventually hh))
    have ht : Tendsto (fun t : ℝ => r-t) atBot atTop := by
      apply tendsto_atTop.2
      intro M
      filter_upwards [eventually_le_atBot (r-M)] with t ht using by linarith
    refine ⟨_,hs.limit.comp ht,fun t ht => ?_⟩
    obtain ⟨⟨_,_,_,hd⟩,_,hP⟩ := hr (r-t) (by linarith)
    refine ⟨?_,hP⟩
    simpa using! hd.scomp t ((hasDerivAt_id' t).const_sub r)
  rintro ⟨γ,hγ,hd⟩
  let z (t : ℝ) := γ (-t)
  have hu (t : ℝ) (ht : 0 ≤ t) := hd (-t) (neg_nonpos.mpr ht)
  refine ⟨z,fun _ => 1,⟨hf,hγ.comp tendsto_neg_atTop_atBot,?_⟩,
    (eventually_ge_atTop (0:ℝ)).mono fun t ht => ⟨one_pos,(hu t ht).2⟩⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  refine ⟨fun h => hp (h ▸ (hu t ht).2),one_ne_zero,continuousAt_const,?_⟩
  simpa [z] using! (hu t ht).1.scomp t (hasDerivAt_id' t).neg

theorem arrives_iff (hf : AnalyticAt ℝ F 0) (hz : F 0 = 0) :
    Arrives F 1 ↔ Departure.Leaves (-F) := by
  simpa [Arrives,Sector,Departure.Leaves] using
    (sector_iff (P := fun w => 0 < w.re) hf hz (by simp))

theorem quadrant_iff (hf : AnalyticAt ℝ F 0) (hz : F 0 = 0) :
    Sector F (fun w => 0 < w.re ∧ 0 < w.im) ↔ Departure.Quadrant (-F) :=
  sector_iff hf hz (by simp)

def reflected (b : Bool) (F : ℂ → ℂ) (w : ℂ) :=
  if b then -F (-w) else F w

theorem analytic_reflected (b : Bool) (h : AnalyticAt ℝ F 0) :
    AnalyticAt ℝ (reflected b F) 0 := by
  cases b
  · exact h
  exact ((show AnalyticAt ℝ F (-(0:ℂ)) by simpa).comp analyticAt_id.neg).neg

theorem Arrives.reflect (h : Arrives F (sign b)) : Arrives (reflected b F) 1 := by
  cases b
  · exact h
  obtain ⟨z,a,h,hh⟩ := h
  refine ⟨fun t => -z t,a,⟨analytic_reflected _ h.analytic,by simpa using h.limit.neg,?_⟩,?_⟩
  · filter_upwards [h.regular] with t ht
    refine ⟨neg_ne_zero.mpr ht.1,ht.2.1,ht.2.2.1,?_⟩
    simpa [reflected] using! ht.2.2.2.neg
  simpa [sign] using hh

theorem arrives_reflected (b : Bool) : Arrives F (sign b) ↔ Arrives (reflected b F) 1 := by
  refine ⟨Arrives.reflect,?_⟩
  cases b
  · exact id
  rintro ⟨z,a,h,hh⟩
  have hf : AnalyticAt ℝ F 0 := by
    have ht : reflected true (reflected true F) = F := by funext w; simp [reflected]
    simpa only [ht] using analytic_reflected true h.analytic
  refine ⟨fun t => -z t,a,⟨hf,by simpa using h.limit.neg,?_⟩,?_⟩
  · filter_upwards [h.regular] with t ht
    refine ⟨neg_ne_zero.mpr ht.1,ht.2.1,ht.2.2.1,?_⟩
    simpa [reflected] using! ht.2.2.2.neg
  simpa [sign] using hh

/-- Coordinates and time for the backward departure test on x > 0. -/
def endpoint (p : Chart) (b : Bool) (m : ℕ) (G : ℂ → ℂ) :=
  -reflected b (orientation p.swap b m • G)

theorem singular (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hd : Divided p m F G) (hg : AnalyticAt ℝ G 0) (h0 : G 0 = 0) :
    Reaches F p b ↔ Departure.Leaves (endpoint p b m G) := by
  rw [reaches_iff hF hz hd hg,arrives_reflected]
  exact arrives_iff (analytic_reflected _ (analyticAt_const.smul hg)) (by simp [reflected,h0])

theorem regular (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hd : Divided p m F G) (hg : AnalyticAt ℝ G 0) (h0 : (G 0).re ≠ 0) :
    Reaches F p b ↔ 0 < (endpoint p b m G 0).re := by
  have ho : orientation p.swap b m ≠ 0 :=
    mul_ne_zero (sign_ne _) (pow_ne_zero _ (sign_ne _))
  have hA : AnalyticAt ℝ (orientation p.swap b m • G) 0 := analyticAt_const.smul hg
  rw [reaches_iff hF hz hd hg,arrives_reflected,
    transverse_iff (analytic_reflected b hA) _ one_ne_zero]
  · simp [endpoint]
  cases b <;> simp [reflected,h0,ho]

end Plane.BlowupLift
