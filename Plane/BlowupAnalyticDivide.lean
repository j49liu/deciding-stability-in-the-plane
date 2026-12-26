import Plane.BlowupJet

/-!
# Division by a power of the exceptional coordinate

Deleting m initial rows costs at most r⁻ᵐ in the absolute bound on a
polydisk of radius r. This argument works across the exceptional line,
including points where the quotient cannot be computed by division.
-/

noncomputable section
namespace Plane.BlowupJet
open Euler.Net AlgebraicSeries Finset Filter Topology

variable {m : ℕ} {B : Index → Pt} {F : Pt → Pt} {z : Pt} {r C : ℝ}

private def shift (m : ℕ) (i : Index) : Index := (i.1+m,i.2)

private theorem shift_inj (m : ℕ) : Function.Injective (shift m) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simpa [shift] using h

theorem divide_majorant (m : ℕ) (h : Majorant B r C) (hr : 0 < r) :
    Majorant (divide m B) r (C/r^m) := by
  intro s
  rw [le_div_iff₀ (by positivity),sum_mul]
  have hs := h (s.image (shift m))
  rw [sum_image (shift_inj m).injOn] at hs
  refine le_trans (le_of_eq (sum_congr rfl (fun i _ => ?_))) hs
  simp only [shift,divide, pow_add]
  ring

theorem majorant_summable (h : Majorant B r C) (hz : ‖z‖ ≤ r) :
    Summable (term B z) := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have h0 : |z 0| ≤ r := (norm_le_pi_norm z 0).trans hz
  have h1 : |z 1| ≤ r := (norm_le_pi_norm z 1).trans hz
  apply summable_norm_iff.mp
  apply summable_of_sum_le (c := C) (fun _ => norm_nonneg _)
  intro s
  refine (sum_le_sum (fun i _ => ?_)).trans (h s)
  rw [term,norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,abs_pow,pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (abs_nonneg _) h0 _) (pow_le_pow_left₀ (abs_nonneg _) h1 _)
    (by positivity) (by positivity)) (norm_nonneg _)

theorem near_majorant (h : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term B z) (F z)) :
    ∃ r C : ℝ, 0 < r ∧ Majorant B r C ∧ ∀ z, ‖z‖ ≤ r → HasSum (term B z) (F z) := by
  obtain ⟨a,ha,hs⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨r,hr,hra⟩ := exists_between ha
  have he (z : Pt) (hz : ‖z‖ ≤ r) : HasSum (term B z) (F z) :=
    hs (by rw [dist_zero_right]; exact hz.trans_lt hra)
  let w : Pt := ![r,r]
  have hw : ‖w‖ ≤ r := by simp [w,norm_point,abs_of_pos hr]
  have hb := (he w hw).summable.norm
  refine ⟨r,∑' i, ‖term B w i‖,hr,?_,he⟩
  intro s
  refine (sum_le_sum (fun i _ => ?_)).trans (hb.sum_le_tsum s (fun _ _ => norm_nonneg _))
  rw [term,norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,abs_pow,pow_add]
  simp [w,abs_of_pos hr]

theorem divide_sum {x y : Pt} (h : HasSum (term B z) x)
    (hd : Divisible m B) (h' : HasSum (term (divide m B) z) y) : x = (z 0^m) • y := by
  have he : HasSum (term B z ∘ shift m) x := by
    apply ((shift_inj m).hasSum_iff _).mpr h
    rintro ⟨i,j⟩ hi
    have hi' : i < m := by
      by_contra! hnot
      exact hi ⟨(i-m,j),by simp [shift,Nat.sub_add_cancel hnot]⟩
    simp [term,hd i j hi']
  apply he.unique
  apply (h'.const_smul (z 0^m)).congr_fun
  intro p
  simp only [Function.comp_apply,shift,term,divide,pow_add,smul_smul]
  ring_nf

theorem divide_near (h : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term B z) (F z))
    (hd : Divisible m B) :
    ∃ G : Pt → Pt, (∀ᶠ z in 𝓝 (0:Pt), HasSum (term (divide m B) z) (G z)) ∧
      (∀ᶠ z in 𝓝 (0:Pt), F z = (z 0^m) • G z) := by
  obtain ⟨r,C,hr,hb,_⟩ := near_majorant h
  let G (z : Pt) := ∑' i, term (divide m B) z i
  have hs : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term (divide m B) z) (G z) := by
    filter_upwards [Metric.ball_mem_nhds (0:Pt) hr] with z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact (majorant_summable (divide_majorant m hb hr) hz.le).hasSum
  exact ⟨G,hs,(h.and hs).mono (fun _ h => divide_sum h.1 hd h.2)⟩

end Plane.BlowupJet
