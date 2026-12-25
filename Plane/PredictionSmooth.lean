import Plane.PredictionGrowth

/-! # The common Taylor series and analytic representatives of the scores -/
noncomputable section
namespace Plane.Return.Focus
open Function Set Real Escape Evolution
open scoped ContDiff

variable {S H : ℕ → Bool → ℝ → ℝ}
  (hS : ∀ i, Sine (fun e (z : Pt) => S e i (z 0)))
  (hH : ∀ i, Sine (fun e (z : Pt) => H e i (z 0)))
  (hs : ∀ e i x, 0 ≤ S e i x ∧ 0 ≤ H e i x) (e : ℕ)

include hS hH hs
theorem rapid_term (i : Bool) : Rapid (term (score (S e) (H e) i)) := by
  let r := score (S e) (H e) i
  let b := fun z : ℂ => ‖z‖^2 * (r (diffSq z) - 3)
  have h₁ : HasTemperateGrowth (fun z => S e i (diffSq z)) :=
    sine_growth (hS i) e diff_growth
  have h₂ : HasTemperateGrowth (fun z => H e i (diffSq z)) :=
    sine_growth (hH i) e diff_growth
  have hi := reciprocal_growth ((HasTemperateGrowth.const (1:ℝ)).add h₁)
    (fun z => le_add_of_nonneg_right (hs e i (diffSq z)).1)
  have hr : HasTemperateGrowth (fun z => r (diffSq z)) := by
    simp only [r,score,value,div_eq_mul_inv]
    exact (h₁.mul hi).sub h₂
  have hb : HasTemperateGrowth b :=
    (hasTemperateGrowth_norm_sq ℂ).mul (hr.sub (.const _))
  have hle (z : ℂ) : b z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (sub_nonpos.mpr (le_trans (sub_le_self _ (hs e i (diffSq z)).2)
      ((value_lt_one (hs e i (diffSq z)).1).le.trans (by norm_num))))
  refine ⟨by simp [term],_,Joint.exp_growth_of_le hb hle,fun z hz => ?_⟩
  simp only [term,ite_eq_right hz,smul_eq_mul,gauss,b,inv_sq,inv_arg,← Real.exp_add,r]
  congr 1
  ring

theorem flat_coeff : ContDiff ℝ ∞ (coeff (score (S e) (H e))) ∧
    ∀ n, iteratedFDeriv ℝ n (coeff (score (S e) (H e))) 0 = 0 := by
  obtain ⟨a,b⟩ := (rapid_term hS hH hs e false).smooth
  obtain ⟨c,d⟩ := (rapid_term hS hH hs e true).smooth
  refine ⟨a.sub c,fun n => ?_⟩
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [coeff,iteratedFDeriv_sub (a.of_le hn) (c.of_le hn)]
  simp only [Pi.sub_apply,b,d,sub_zero]

theorem common_jet : ContDiff ℝ ∞ (field (score (S e) (H e))) ∧
    ∀ n, iteratedFDeriv ℝ n (field (score (S e) (H e))) 0 =
      iteratedFDeriv ℝ n (fun z : ℂ => Complex.I*z) 0 := by
  let b := coeff (score (S e) (H e))
  obtain ⟨hb,h0⟩ := flat_coeff hS hH hs e
  refine ⟨regular hb,fun n => ?_⟩
  let J := fun z : ℂ => Complex.I*z
  let v := fun z : ℂ => b z • z
  have hi : ContDiff ℝ ∞ (id : ℂ → ℂ) := contDiff_id
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hv : ContDiff ℝ n v := (hb.smul hi).of_le hn
  have hJ : ContDiff ℝ n J := contDiff_const.mul contDiff_id
  have hz : iteratedFDeriv ℝ n v 0 = 0 := by
    have h := norm_iteratedFDeriv_smul_le hb hi 0 hn
    simp only [h0,norm_zero,mul_zero,zero_mul,Finset.sum_const_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have he : field (score (S e) (H e)) = v + J := by
    funext z; simp [field,v,b,J,Complex.real_smul,add_mul]
  rw [he,iteratedFDeriv_add hv hJ,Pi.add_apply,hz,zero_add]

theorem score_extension (i : Bool) :
    ∃ g : ℂ → ℂ, (∀ x : ℝ, g x = ↑(score (S e) (H e) i x)) ∧
      ∀ x : ℝ, AnalyticAt ℂ g (x:ℂ) := by
  obtain ⟨s,h₁,h₁'⟩ := (hS i).entire e
  obtain ⟨u,h₂,h₂'⟩ := (hH i).entire e
  let v := fun z : ℂ => fun _ : Fin 2 => z
  have hv : Differentiable ℂ v := by unfold v; fun_prop
  have a := (h₁.comp hv).differentiableOn.analyticOnNhd isOpen_univ
  have b := (h₂.comp hv).differentiableOn.analyticOnNhd isOpen_univ
  refine ⟨fun z => s (v z) / (1+s (v z)) - u (v z),fun x => ?_,fun x => ?_⟩
  · simp only [show s (v x) = (S e i x : ℂ) from h₁' (fun _ => x),
        show u (v x) = (H e i x : ℂ) from h₂' (fun _ => x)]
    simp [score,value]
  · have hx : 1 + (s ∘ v) (x : ℂ) ≠ 0 := by
      rw [Function.comp_apply,show s (v x) = (S e i x : ℂ) from h₁' (fun _ => x)]
      exact_mod_cast (show 1 + S e i x ≠ 0 from (by linarith [(hs e i x).1]))
    have h := a (x:ℂ) (mem_univ _)
    exact (h.div (analyticAt_const.add h) hx).sub (b _ (mem_univ _))

end Plane.Return.Focus
