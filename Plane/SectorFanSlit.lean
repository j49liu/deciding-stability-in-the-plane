import Plane.SectorFanCut

/-!
# A continuous slit disjoint from a closed sector

Move the base direction slightly into the opposite region. The angular
displacement tends to zero at both endpoint radii, even if two arms
have the same limiting direction.
-/
noncomputable section
namespace Plane.Sector.Fan
open Slit Monodromy Filter Set Topology Real
open scoped Classical

variable {ι : Type} {R : ℝ} (P : Fan ι R)

private def cap (R r : ℝ) := max 0 (min r (R-r))

private def width (i : ι) (r : ℝ) :=
  min (cap R r) ((π - |P.angle i r|) / 2)

private theorem width_nonneg (i : ι) (r : ℝ) : 0 ≤ P.width i r := by
  have hb : |P.angle i r| ≤ π := by
    rw [angle, phase, Complex.log_im]
    exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  exact le_min (le_max_left _ _) (div_nonneg (sub_nonneg.mpr hb) (by norm_num))

private theorem width_cont (i : ι) : Continuous (P.width i) := by
  have hc : Continuous (cap R) := by unfold cap; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r ∈ Ioo 0 R
  · have ha := (P.angle_cont i).continuousAt (isOpen_Ioo.mem_nhds hr)
    exact hc.continuousAt.min ((continuousAt_const.sub ha.abs).div_const 2)
  have hz : cap R r = 0 := by
    unfold cap
    rw [max_eq_left]
    by_cases h : r ≤ 0
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (sub_nonpos.mpr (le_of_not_gt
        (fun h' => hr ⟨lt_of_not_ge h, h'⟩)))
  have ht : P.width i r = 0 :=
    le_antisymm ((min_le_left _ _).trans_eq hz) (P.width_nonneg i r)
  rw [ContinuousAt, ht]
  exact squeeze_zero (P.width_nonneg i) (fun _ => min_le_left _ _)
    (by simpa [hz] using hc.tendsto r)

private theorem width_lt (i : ι) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    0 < P.width i r ∧ P.width i r < π - |P.angle i r| := by
  have ha : 0 < π - |P.angle i r| := sub_pos.mpr (abs_lt.mpr (P.angle_mem i hr))
  have hb : 0 < cap R r :=
    lt_max_of_lt_right (lt_min hr.1 (sub_pos.mpr hr.2))
  exact ⟨lt_min hb (half_pos ha), (min_le_right _ _).trans_lt (half_lt_self ha)⟩

variable [Fintype ι] [Nonempty ι]

theorem excluded (A : P.Cut) :
    ∃ v : ℝ → ℂ, ContinuousOn v (Ici 0) ∧ (∀ r, 0 ≤ r → ‖v r‖ = 1) ∧
      ∀ z ∈ closure (P.region A), z ≠ 0 → ‖z‖ < R → ¬ On (v ‖z‖) z := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let θ (r : ℝ) := if i ∈ A.val then -π + P.width i r else π - P.width i r
  have hc : Continuous θ := by
    by_cases hi : i ∈ A.val
    · simp only [θ, ite_eq_left hi]
      exact (continuous_const (y := -π)).add (P.width_cont i)
    · simp only [θ, ite_eq_right hi]
      exact (continuous_const (y := π)).sub (P.width_cont i)
  have hb (r : ℝ) (hr : r ∈ Ioo 0 R) : θ r ∈ Ioo (-π) π := by
    obtain ⟨hp,hl⟩ := P.width_lt i hr
    unfold θ
    split <;> constructor <;> linarith [abs_nonneg (P.angle i r), pi_pos]
  let v (r : ℝ) := turn (P.base r) (θ r)
  have hv (r : ℝ) (hr : 0 ≤ r) : ‖v r‖ = 1 := norm_turn (P.unit r hr) _
  refine ⟨v, ?_, hv, ?_⟩
  · exact (((Complex.continuous_ofReal.comp hc).mul continuous_const).cexp.continuousOn).mul
      P.curve.neg
  intro z hz hn hR hon
  have hr : ‖z‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hn,hR⟩
  have he : P.arg z = θ ‖z‖ :=
    ((phase_eq_on (P.unit _ hr.1.le) (hv _ hr.1.le) hn).mpr hon).trans
      (phase_turn (P.unit _ hr.1.le) (hb _ hr))
  have hlt := (P.width_lt i hr).2
  by_cases hi : i ∈ A.val
  · have hlo : P.arg z < P.angle i ‖z‖ := by
      rw [he, show θ ‖z‖ = -π + P.width i ‖z‖ from ite_eq_left hi]
      linarith [neg_le_abs (P.angle i ‖z‖)]
    have ho := P.strip_open (a := fun _ => -π) continuousOn_const (P.angle_cont i)
      (fun _ h => (P.angle_mem i h).2.le)
    obtain ⟨y,hy,hA⟩ := mem_closure_iff.mp hz _ ho
      ⟨hr, (hb _ hr).1.trans_eq he.symm, hlo⟩
    exact hy.2.2.not_ge ((((P.mem_region A y).mp hA).2.2 i).1 hi).le
  · have hhi : P.angle i ‖z‖ < P.arg z := by
      rw [he, show θ ‖z‖ = π - P.width i ‖z‖ from ite_eq_right hi]
      linarith [le_abs_self (P.angle i ‖z‖)]
    have ho := P.strip_open (b := fun _ => π) (P.angle_cont i) continuousOn_const
      (fun _ _ => le_rfl)
    obtain ⟨y,hy,hA⟩ := mem_closure_iff.mp hz _ ho
      ⟨hr, hhi, he.trans_lt (hb _ hr).2⟩
    exact hy.2.1.not_ge ((((P.mem_region A y).mp hA).2.2 i).2 hi).le

end Plane.Sector.Fan
