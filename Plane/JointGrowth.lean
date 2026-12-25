import Plane.JointSigns

/-!
# Temperate growth for the two ingredients of the joint construction

The rational coefficients of the auxiliary field have denominators at
least one. The crossing family already comes with derivative bounds on
the tails. Compactness supplies bounds on the missing central interval.
-/

namespace Plane.Joint
open Function Set Escape
open scoped ContDiff

theorem inv_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : HasTemperateGrowth f) (hl : ∀ x, 1 ≤ f x) :
    HasTemperateGrowth (fun x => (f x)⁻¹) := by
  have hr : range f ⊆ Ici 1 := by rintro _ ⟨x,rfl⟩; exact hl x
  have hi : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) (Ici 1) :=
    contDiffOn_id.inv (fun _ hx => (zero_lt_one.trans_le hx).ne')
  refine HasTemperateGrowth.comp' hr (uniqueDiffOn_Ici 1) hi ?_ hf
  intro N
  refine ⟨0,N.factorial,by positivity,fun n hn x hx => ?_⟩
  have h₁ : 1 ≤ x := hx
  have hp := zero_lt_one.trans_le h₁
  have ht : ContDiffAt ℝ n (Inv.inv : ℝ → ℝ) x := contDiffAt_id.inv hp.ne'
  rw [pow_zero,mul_one,norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 1) ht hx,iteratedDeriv_eq_iterate,
    iter_deriv_inv,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ))]
  have he : (-1 - n : ℤ) = -((n+1:ℕ):ℤ) := by omega
  rw [he,zpow_neg,zpow_natCast,norm_inv,norm_pow,Real.norm_of_nonneg hp.le]
  refine (mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ h₁))).trans ?_
  exact_mod_cast Nat.factorial_le hn

variable {U V : ℕ → ℕ → Prop} {H : Formula} {K : ℕ → ℝ → ℝ}

theorem cross_growth (hk : Cross.Data V K) (j : ℕ) :
    HasTemperateGrowth (fun z : ℂ => K j (‖z‖^2)) := by
  have ht : HasTemperateGrowth (K j) := by
    refine ⟨(hk.smooth j).of_le le_top,fun n => ?_⟩
    obtain ⟨d,hd⟩ := hk.growth n
    obtain ⟨C,hC,hb⟩ := hd j
    have hc := (hk.smooth j).continuous_iteratedFDeriv (m := n) le_top
    obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨d,max C B,fun t => ?_⟩
    rcases le_total 1 |t| with h|h
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (hb _ h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact ((hB t (abs_le.mp h)).trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right (hC.le.trans (le_max_left _ _)) (one_le_pow₀ (by simp)))
  exact ht.comp (hasTemperateGrowth_norm_sq ℂ)

private theorem evaluate {f : ℕ → Pt → ℝ} (h : Sine f) (e : ℕ) :
    HasTemperateGrowth (fun z : ℂ => f e ![z.re,z.im]) := by
  induction h with
  | const => exact .const _
  | param => exact .const _
  | coord i =>
    fin_cases i
    · exact Complex.hasTemperateGrowth_re
    · exact Complex.hasTemperateGrowth_im
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | sin _ _ hf => exact Real.hasTemperateGrowth_sin.comp hf

theorem aux_growth (hh : BandScore U H) (e : ℕ) :
    HasTemperateGrowth (aux H e) := by
  have hg : HasTemperateGrowth (fun z : ℂ => H e z.re z.im) := evaluate hh.syntax_ e
  have hx := Complex.hasTemperateGrowth_re
  have hy := Complex.hasTemperateGrowth_im
  have hc (a : ℝ) := HasTemperateGrowth.const (E := ℂ) a
  have hH := inv_growth ((hc 1).add hg) (fun z => le_add_of_nonneg_right (hh.nonneg e z.re z.im))
  have hr := inv_growth ((hc 1).add (hx.pow 2)) (fun z => le_add_of_nonneg_right (sq_nonneg _))
  have hi := inv_growth ((hc 1).add (hy.pow 2)) (fun z => le_add_of_nonneg_right (sq_nonneg _))
  have hs := (Real.hasTemperateGrowth_sin.comp hy).pow 2
  have ha : HasTemperateGrowth (fun z : ℂ => A (H e z.re z.im) z.re z.im) := by
    simp only [A,div_eq_mul_inv]
    exact (((((hc 2).mul hg).sub (hc 1)).mul hH).sub ((hc 2).mul hi)).sub
      (((hc 16).add (hx.pow 2)).mul hs)
  have hd : HasTemperateGrowth (fun z : ℂ => D z.re z.im) := by
    simp only [D,one_div]
    exact hs.add hr
  have h₁ := (hx.mul ((hc 1).add (hy.pow 2))).mul ((hc (-1)).add ((hx.pow 2).mul ha))
  have h₂ := hy.neg.mul hd
  have he : aux H e = (fun z => (aux H e z).re • (1:ℂ) + (aux H e z).im • Complex.I) := by
    funext z
    apply Complex.ext <;> simp
  rw [he]
  exact (h₁.smul (.const (1:ℂ))).add (h₂.smul (.const Complex.I))

end Plane.Joint
