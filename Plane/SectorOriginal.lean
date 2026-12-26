import Plane.SectorLemma
import Plane.BlowupLiftResult
import Plane.AlgebraicCharacteristic

/-!
# Departure for the original analytic field

Inside a sector the speed multiplier is strictly positive. Retiming
the divided orbit gives an outgoing characteristic of the original
field. A separate test remains for invariant boundary half-orbits.
-/
namespace Plane.Sector
open Filter Topology Set AlgebraicSeries

variable {X : ℂ → ℂ} {R r : ℝ}

/-- Instability from an outgoing characteristic depends only on the germ. -/
theorem outgoing_original (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0)
    (h : Characteristic (-X)) : ¬ ODE.LS X := by
  obtain ⟨M⟩ := model ha hz
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp M.eq
  have he' (z : ℂ) (h : ‖z‖ < r) : M.F z = X z := he (by simpa using h)
  rw [← (AlgebraicSeries.stability M.lip hr he').1]
  exact AlgebraicSeries.outgoing M.lip M.zero
    (h.transfer hr (fun z h => congrArg Neg.neg (he' z h).symm))

private theorem rescale_original {Y : ℂ → ℂ} (M : Model Y) {S : Set ℂ} {x : ℂ}
    (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hR : 0 < R)
    (hx : x ≠ 0) (ht : M.flow.Attracted x) (hd : M.flow.HasDirection x)
    (hs : ∀ t, 0 ≤ t → M.flow.run x t ∈ S) (c : ℂ → ℝ)
    (hc : ∀ z ∈ S, z ≠ 0 → ‖z‖ < R →
      ContinuousAt c z ∧ 0 < c z ∧ (-X) z = c z • M.F z) :
    Characteristic (-X) := by
  let z := M.flow.run x
  let a := fun t => (c (z t))⁻¹
  have h : ∀ᶠ t in atTop, z t ≠ 0 ∧ 0 < a t ∧ ContinuousAt a t ∧
      HasDerivAt z (a t • (-X) (z t)) t := by
    filter_upwards [eventually_ge_atTop (0:ℝ),ht.small hR] with t ht₀ hsmall
    have hn : z t ≠ 0 := M.reverses.nonzero hx ht₀ (ht.1 t ht₀)
    obtain ⟨hct,hp,he⟩ := hc (z t) (hs t ht₀) hn hsmall
    have hd' : HasDerivAt z (M.F (z t)) t := M.solves x t ht₀ (ht.1 t ht₀)
    refine ⟨hn,inv_pos.mpr hp,(hct.comp hd'.continuousAt).inv₀ hp.ne',?_⟩
    rw [he,show a t = (c (z t))⁻¹ from rfl,inv_smul_smul₀ hp.ne']
    exact hd'
  apply (BlowupLift.characteristic_iff ha.neg (by simp [hz])).mpr
  refine ⟨z,a,⟨ha.neg,ht.2,?_⟩,hd,h.mono fun _ h => h.2.1⟩
  exact h.mono fun _ h => ⟨h.1,h.2.1.ne',h.2.2⟩

theorem interior_original (D : Reduction X R) {S : Set ℂ} {b : Evolution ℂ} {x : ℂ}
    (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hR : 0 < R) (ho : D.Oriented S b)
    (hx : x ≠ 0) (ht : b.Attracted x) (hd : b.HasDirection x)
    (hs : ∀ t, 0 ≤ t → b.run x t ∈ S) : Characteristic (-X) := by
  rcases ho with ⟨h,rfl⟩|⟨h,rfl⟩
  · apply rescale_original D.pos ha hz hR hx ht hd hs (-D.c)
    intro z hs' hn hr
    obtain ⟨hc,he,_,hp,_⟩ := D.data z hn hr
    refine ⟨hc.neg,neg_pos.mpr (h z hs'),?_⟩
    rw [Pi.neg_apply,Pi.neg_apply,he,hp,neg_smul]
  apply rescale_original D.neg ha hz hR hx ht hd hs D.c
  intro z hs' hn hr
  obtain ⟨hc,he,_,_,hp⟩ := D.data z hn hr
  refine ⟨hc,h z hs',?_⟩
  rw [Pi.neg_apply,he,hp,smul_neg]

variable {ι : Type} [Fintype ι] [Nonempty ι] (D : Reduction X R) (P : Fan ι r)

def BoundaryDeparture :=
  ∃ (i : P.Cut) (b d : Evolution ℂ), D.Oriented (P.region i) b ∧ b.Reverses d ∧
    ∃ x, x ≠ 0 ∧ b.Attracted x ∧ b.HasDirection x ∧ (∀ t, 0 ≤ t → ‖b.run x t‖ < r) ∧
      ∀ t, 0 ≤ t → b.run x t ∈ frontier (P.region i) ∧
        LocalInvariant b d (P.region i) (b.run x t)

theorem Reduction.original (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0) (hn : ¬ X =ᶠ[𝓝 0] 0)
    (hr : 0 < r) (hle : r ≤ R) (hp : P.Equilibria X) :
    ¬ ODE.LS X ↔ Characteristic (-X) ∨ BoundaryDeparture D P := by
  have h := (D.criterion P ha hz hn hr hle hp).1
  constructor
  · intro hu
    obtain ⟨i,b,d,ho,hb,x,hx,ht,hd,hs,hi|hf⟩ := h.mp hu
    · exact .inl (interior_original D ha hz (hr.trans_le hle) ho hx ht hd hi)
    exact .inr ⟨i,b,d,ho,hb,x,hx,ht,hd,hs,hf⟩
  rintro (hc|⟨i,b,d,ho,hb,x,hx,ht,hd,hs,hf⟩)
  · exact outgoing_original ha hz hc
  exact h.mpr ⟨i,b,d,ho,hb,x,hx,ht,hd,hs,.inr hf⟩

/-- The two tests for a nonisolated equilibrium of a nonzero analytic germ. -/
theorem sector_original (ha : AnalyticAt ℝ X 0) (hz : X 0 = 0)
    (hn : ¬ X =ᶠ[𝓝 0] 0) (hi : ¬ Cycle.Isolated X) :
    ∃ (R r : ℝ) (D : Reduction X R) (m : ℕ) (P : Fan (Fin (m+1)) r),
      0 < r ∧ r ≤ R ∧ P.Equilibria X ∧
      (¬ ODE.LS X ↔ Characteristic (-X) ∨ BoundaryDeparture D P) := by
  obtain ⟨R,r,D,m,P,hr,hle,hp,_⟩ := sector_lemma ha hz hn hi
  exact ⟨R,r,D,m,P,hr,hle,hp,D.original P ha hz hn hr hle hp⟩

end Plane.Sector
