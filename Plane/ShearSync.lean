import Plane.ShearRaw
import Plane.ArmQuery
import Plane.FoliateGrowth

/-! # Following the zero set and the foliation through the same charts -/
noncomputable section
namespace Plane.Foliate.Route
open Euler.Net AlgebraicSeries BlowupJet Filter Topology
open Resolve (Expansion Jet GermMap Off incident off_chart chart_ne_zero chart_tendsto)

def Linked (a : Option Bool) (H F : GermMap) :=
  ∀ᶠ z in 𝓝 (0:Pt), z ≠ 0 → (F z = 0 ↔ Off a z ∧ H z = 0)

variable {A B : Jet} {F G H K : GermMap} {a : Option Bool} {b s : Bool}
  {c : ℝ} {m n : ℕ} {ψ : ℝ → ℝ}

theorem Linked.start (F : GermMap) : Linked none F F := by
  filter_upwards with z hz
  simp [Off,hz]

theorem Linked.clear (h : Linked a H F) (hh : Expansion B H) (hn : H 0 ≠ 0) : Alone F := by
  filter_upwards [h,hh.analytic.continuousAt.eventually_ne hn] with z hz hu he
  exact by_contra fun hn => hu ((hz hn).mp he).2

theorem Linked.step (h : Linked a H F) (hc : s = true → c = 0)
    (hh : ∀ᶠ z in 𝓝 (0:Pt), H (chart s c z) = z 0 ^ n • K z)
    (hs : Step A F s c m G) : Linked (some (incident a s c)) K G := by
  have ht : Tendsto (fun z : Pt => z 1) (𝓝 0) (𝓝 0) := (continuous_apply 1).continuousAt
  filter_upwards [off_chart a hc,hh,hs.factor,(chart_tendsto s c).eventually h,
    ht.eventually (axis_nonzero hs.expansion hs.leading.divide)] with z ho hh hg hf hy hz
  by_cases hx : z 0 = 0
  · have he : (![0,z 1] : Pt) = z := by funext i; fin_cases i <;> first | exact hx.symm | rfl
    have hv : z 1 ≠ 0 := fun hu => hz (by rw [← he,hu]; funext i; fin_cases i <;> rfl)
    rw [he] at hy
    simp [Off,hx,hy hv]
  have he : G z = 0 ↔ F (chart s c z) = 0 := by
    constructor
    · intro hu
      have hd := fderiv_adj s c z (F (chart s c z))
      rw [hg,hu,smul_zero,map_zero] at hd
      exact (smul_eq_zero.mp hd.symm).resolve_left (mul_ne_zero (sign_ne s) hx)
    intro hu
    rw [hu,show adj s c z 0 = 0 by funext i; fin_cases i <;> simp [adj]] at hg
    exact (smul_eq_zero.mp hg.symm).resolve_left (pow_ne_zero _ hx)
  rw [he,hf (chart_ne_zero hx s c),ho,hh,smul_eq_zero,or_iff_right (pow_ne_zero _ hx)]

theorem Linked.mark (h : Linked (some false) H F) (hh : Expansion B H)
    (hm : Resolve.Mark B H n ψ) :
    ∀ᶠ z in 𝓝 (0:Pt), z ≠ 0 → (F z = 0 ↔ z 1 = ψ (z 0)) := by
  filter_upwards [h,hm.zero_set hh] with z hz hh hn
  rw [hz hn,hh,and_iff_right_iff_imp]
  intro he
  refine ⟨fun hx => hn ?_,by simp⟩
  rw [hx,hm.zero] at he
  funext i
  fin_cases i
  · exact hx
  exact he

end Plane.Foliate.Route
