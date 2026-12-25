import Plane.FocusFlow

/-! # Inverse squared radius and the eventual bit -/

noncomputable section
namespace Plane.Return.Focus
open Filter Topology Set Real
open Plane.Cutoff (spin spin_norm spin_return)

namespace Model
variable {R : Bool → ℝ → ℝ} (h : Model R)

lemma spin_term (A : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    term A (spin r t) = amp A (1/r^2) t := by
  have hn : spin r t ≠ 0 := norm_pos_iff.mp ((spin_norm hr.le t).symm ▸ hr)
  have hi : (spin r t).im = r*sin t := by simp [spin,Complex.exp_ofReal_mul_I_im]
  have he : (spin r t).re = r*cos t := by simp [spin,Complex.exp_ofReal_mul_I_re]
  have hh : arg (spin r t) = 1/r^2*cos (2*t) := by
    rw [arg,T,spin_norm hr.le,hi,he,cos_two_mul']
    field_simp
  rw [term,ite_eq_right hn,hh,T,spin_norm hr.le,amp]

lemma spin_coeff {r : ℝ} (hr : 0 < r) (t : ℝ) :
    coeff R (spin r t) = amp (R false) (1/r^2) t - amp (R true) (1/r^2) t := by
  rw [coeff,Pi.sub_apply,spin_term _ hr,spin_term _ hr]

def U (r t : ℝ) := 1 / ‖h.flow.run r t‖^2

theorem turn (i : Bool) {r : ℝ} (hr : 0 < r) :
    Turn (R i) (R (!i)) (if i then 1 else -1) (1/r^2) (h.U r) := by
  refine ⟨by cases i <;> simp,by simp [U,h.flow.start,abs_of_pos hr],fun t _ => ?_⟩
  have hn : 0 < ‖h.flow.run r t‖ := h.norm_pos (by simpa using hr.ne') t
  have hc : coeff R (h.flow.run r t) = amp (R false) (h.U r t) t -
      amp (R true) (h.U r t) t := by
    conv => lhs; rw [h.from_axis hr.le]
    exact spin_coeff hn t
  have hd := (hasDerivAt_const t (1:ℝ)).div ((h.norm_rate r t).pow 2) (pow_ne_zero 2 hn.ne')
  rw [hc] at hd
  convert! hd using 1
  cases i <;> simp only [drift,U,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
    ite_false,Pi.pow_apply] <;> field_simp <;> ring

theorem near_turn (i : Bool) :
    Near fun x => ∃ V, Turn (R i) (R (!i)) (if i then 1 else -1) (1/x^2) V ∧
      V (2*π) = 1/(h.P x)^2 :=
  ⟨1,one_pos,fun _ hx => ⟨_,h.turn i hx.1,rfl⟩⟩

end Model

variable {p : ℕ → Bool} {S H : Bool → ℝ → ℝ} {i : Bool}

theorem Scores.model (hs : Scores p S H) (hc : ContDiff ℝ 1 (coeff (score S H))) :
    Model (score S H) := ⟨hs.le_one,hc⟩

theorem Scores.classification (hs : Scores p S H) (hc : ContDiff ℝ 1 (coeff (score S H)))
    (hp : ∀ᶠ n in atTop, p n = i) :
    (ODE.LS (field (score S H)) ↔ i = true) ∧ (ODE.LAS (field (score S H)) ↔ i = true) := by
  let m := hs.model hc
  rw [← m.realizes.ls,← m.realizes.las]
  exact hs.outcome hp (m.sectionData one_pos) (m.near_turn i)

theorem Scores.displacement (hs : Scores p S H) (hc : ContDiff ℝ 1 (coeff (score S H)))
    (hp : ∀ᶠ n in atTop, p n = i) :
    Near fun r => if i then (hs.model hc).P r < r else r < (hs.model hc).P r := by
  let m := hs.model hc
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hs.strict hp)
  refine ⟨1/(|M|+1),by positivity,fun x hx => ?_⟩
  have hx0 := hx.1
  have hx1 : x < 1 := hx.2.trans_le (div_le_self zero_le_one (by linarith [abs_nonneg M]))
  have hbound : M ≤ 1/x^2 := by
    apply le_trans (b := 1/x)
    · rw [le_div_iff₀ hx0]
      nlinarith [(lt_div_iff₀ (by positivity : 0 < |M|+1)).mp hx.2,le_abs_self M]
    · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hy := (m.germ one_pos).positive x ⟨hx0,hx1⟩
  have hh : (if i then (1:ℝ) else -1)*(1/x^2) < (if i then (1:ℝ) else -1)*(1/(m.P x)^2) :=
    hM _ hbound _ _ (m.turn i hx0)
  cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,neg_mul,neg_lt_neg_iff]
    at hh ⊢
  · by_contra! hbad
    exact (not_le.mpr hh) (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  · by_contra! hbad
    exact (not_le.mpr hh) (one_div_le_one_div_of_le (by positivity) (by nlinarith))

end Plane.Return.Focus
