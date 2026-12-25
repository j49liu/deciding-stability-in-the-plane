import Plane.ReverseDrift

/-! # Backward escape for the sine example at every positive speed -/
noncomputable section
namespace Plane.Escape
open Plane.Evolution

def coords : ℂ ≃L[ℝ] Pt := Complex.equivRealProdCLM.trans
  (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv

variable (K : ℂ ≃L[ℝ] Pt) (c : ℂ → ℝ) {H : Formula} {M e : ℕ}

def scaled (M : ℕ) (H : Formula) (e : ℕ) (z : ℂ) :=
  c z • K.symm (field M H e (K z))

def component (M : ℕ) (H : Formula) (e : ℕ) (i : Fin 2) (z : ℂ) :=
  rate M (H e (K z 0) (K z 1)) (K z 0) (K z 1) i

def drift (M : ℕ) (H : Formula) (e : ℕ) (i : Fin 2) (z : ℂ) :=
  -2 * c z * component K M H e i z * K z i ^ 2

theorem sqRate {b : Evolution ℂ}
    (hs : b.Solves (fun z => -scaled K c M H e z)) (hb : b.ForwardComplete)
    (i : Fin 2) (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => K (b.run z s) i ^ 2) (drift K c M H e i (b.run z t)) t := by
  let L : ℂ →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp K.toContinuousLinearMap
  have hd := (L.hasFDerivAt.comp_hasDerivAt t (hs z t ht (hb z t ht))).pow 2
  convert! hd using 1
  simp only [L, drift, component, scaled, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, map_neg, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply]
  simp [field]
  ring

theorem reverse_escape (hf : EscapeFamily H M) (hc : ∀ z, 0 < c z)
    {b : Evolution ℂ} (hs : b.Solves (fun z => -scaled K c M H e z))
    (hb : b.ForwardComplete) (x : ℂ) (hx : x ≠ 0) : b.Escapes x := by
  have hv (i : Fin 2) : Continuous fun z => K z i ^ 2 := by fun_prop
  refine successive hb (hv 1) (hv 0) (sqRate K c hs hb 1) (sqRate K c hs hb 0)
    ?_ ?_ ?_ x hx
  · intro z
    have hr : component K M H e 1 z < 0 := rate_y_neg M (hf.score.nonneg _ _ _) _ _
    have hp : 0 < -2 * c z * component K M H e 1 z :=
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (hc z)) hr
    exact ⟨mul_nonneg hp.le (sq_nonneg _),fun he => (mul_eq_zero.mp he).resolve_left hp.ne'⟩
  · intro z hz
    have hy : K z 1 = 0 := sq_eq_zero_iff.mp hz
    have hr : component K M H e 0 z < 0 :=
      rate_x_neg_of_A M (hf.score.nonneg _ _ _) (A_neg_of_low_height (hf.score.nonneg _ _ _)
        (by simp [hy]) _).le
    have hp : 0 < -2 * c z * component K M H e 0 z :=
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (hc z)) hr
    exact ⟨mul_nonneg hp.le (sq_nonneg _),fun he => (mul_eq_zero.mp he).resolve_left hp.ne'⟩
  · intro z
    refine ⟨sq_nonneg _,sq_nonneg _,fun hi hj => K.injective ?_⟩
    rw [map_zero]
    funext i
    fin_cases i
    · exact sq_eq_zero_iff.mp hj
    · exact sq_eq_zero_iff.mp hi

end Plane.Escape
