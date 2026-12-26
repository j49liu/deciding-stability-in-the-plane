import Plane.PadFlow
import Plane.CauchyCover

/-! # Gevrey estimates on compact sets in the product -/
noncomputable section
namespace Plane.Pad
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def OnCompact (F : E → E) := ∀ σ : ℝ, 1 < σ → ∀ K : Set E, IsCompact K →
    ∃ A : ℝ, 0 < A ∧ ∀ k x, x ∈ K →
      ‖iteratedFDeriv ℝ k F x‖ ≤ A^(k+1) * (k.factorial : ℝ)^σ

private theorem linear_bound {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k L x‖ ≤ max ‖L x‖ ‖L‖ := by
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero]; exact le_max_left _ _
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv]
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero]; exact le_max_right _ _
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k),Pi.zero_apply,norm_zero]
      exact le_max_of_le_right (norm_nonneg _)

theorem gevrey (n : ℕ) {F : E → E} (hs : ContDiff ℝ ∞ F) (hg : OnCompact F) :
    OnCompact (field n F) := by
  intro σ hσ K hK
  let p := ContinuousLinearMap.fst ℝ E (Extra n)
  let L := (-10:ℝ) • ContinuousLinearMap.snd ℝ E (Extra n)
  obtain ⟨a,ha,hb⟩ := hg σ hσ _ (hK.image p.continuous)
  obtain ⟨b,ht⟩ := hK.exists_bound_of_continuousOn L.continuous.continuousOn
  let A := max (max 1 a) (max b ‖L‖)
  have hA : 1 ≤ A := le_max_of_le_left (le_max_left _ _)
  have haA : a ≤ A := le_max_of_le_left (le_max_right _ _)
  refine ⟨A,zero_lt_one.trans_le hA,fun k x hx => ?_⟩
  have hn : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  let B := A^(k+1) * (k.factorial : ℝ)^σ
  have hB : A ≤ B := by
    refine (le_self_pow₀ hA (Nat.succ_ne_zero k)).trans (le_mul_of_one_le_right
      (pow_nonneg (zero_le_one.trans hA) _) (Real.one_le_rpow ?_ (by linarith)))
    exact_mod_cast Nat.factorial_pos k
  have hL : ‖iteratedFDeriv ℝ k L x‖ ≤ B :=
    (linear_bound L x k).trans ((max_le_max (ht x hx) le_rfl).trans
      ((le_max_right _ _).trans hB))
  have hf : ‖iteratedFDeriv ℝ k (F ∘ p) x‖ ≤ B := by
    rw [p.iteratedFDeriv_comp_right hs x hn]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans
        ((hb k (p x) ⟨x,hx,rfl⟩).trans ?_))
    · simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le haA _) (by positivity)
  change ‖iteratedFDeriv ℝ k (fun z => ((F ∘ p) z,L z)) x‖ ≤ B
  rw [iteratedFDeriv_prodMk (hs.comp p.contDiff).contDiffAt L.contDiff.contDiffAt hn]
  apply ContinuousMultilinearMap.opNorm_le_bound ((zero_le_one.trans hA).trans hB)
  intro v
  rw [ContinuousMultilinearMap.prod_apply,Prod.norm_def]
  exact max_le ((ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hf (by positivity)))
    ((ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hL (by positivity)))

end Plane.Pad
