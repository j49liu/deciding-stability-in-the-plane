import Plane.ChooseRayTaylor

/-!
# Regrouping a bivariate Taylor series by degree

A majorant on a single closed polydisk supplies a bound on the norm of
each multilinear coefficient and simultaneous Taylor remainder estimates.
-/
noncomputable section
namespace Plane.AlgebraicSeries
open Euler.Net Finset Filter
open scoped NNReal
open ContinuousMultilinearMap

abbrev Index := ℕ × ℕ
abbrev Row := (n : ℕ) × Fin (n + 1)

def pair : Row ≃ Index where
  toFun i := (i.2,i.1-i.2)
  invFun i := ⟨i.1+i.2,⟨i.1,by omega⟩⟩
  left_inv := by
    rintro ⟨n,⟨i,hi⟩⟩
    dsimp
    have he : i + (n-i) = n := by omega
    exact Sigma.ext he ((Fin.heq_ext_iff (congrArg Nat.succ he)).mpr rfl)
  right_inv := by intro i; simp

@[simp] theorem pair_apply (n : ℕ) (i : Fin (n+1)) :
    pair ⟨n,i⟩ = (i.val,n-i.val) := rfl

def term (A : Index → Pt) (z : Pt) (i : Index) := (z 0^i.1 * z 1^i.2) • A i

def Majorant (A : Index → Pt) (r C : ℝ) :=
  ∀ s : Finset Index, ∑ i ∈ s, r^(i.1+i.2)*‖A i‖ ≤ C

def proj (i : Fin 2) : Pt →L[ℝ] ℝ := ContinuousLinearMap.proj i

def slot (i j : ℕ) : Fin 2 := if j < i then 0 else 1

def series (A : Index → Pt) : Isolates.Series := fun n =>
  ∑ i : Fin (n+1), (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (A (i.val,n-i.val))).compContinuousLinearMap
    (fun j => proj (slot i.val j.val))

variable {A : Index → Pt} {C r : ℝ} {F : Pt → Pt}

private theorem prod_slot (n : ℕ) (i : Fin (n+1)) (z : Pt) :
    ∏ j : Fin n, proj (slot i.val j.val) z = z 0^i.val * z 1^(n-i.val) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => proj (slot i.val j) z)]
  have h := prod_range_add (fun j => proj (slot i.val j) z) i.val (n-i.val)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] at h
  rw [h]
  congr 1
  · rw [← card_range i.val,← prod_const,card_range]
    exact prod_congr rfl (fun j hj => by rw [slot,ite_eq_left (mem_range.mp hj)];rfl)
  · rw [← card_range (n-i.val),← prod_const,card_range]
    exact prod_congr rfl (fun j _ => by rw [slot,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..))];rfl)

theorem diagonal (A : Index → Pt) (n : ℕ) (z : Pt) :
    series A n (fun _ => z) = ∑ i : Fin (n+1), term A z (pair ⟨n,i⟩) := by
  rw [series,_root_.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [compContinuousLinearMap_apply,mkPiRing_apply,prod_slot]
  rfl

theorem grouped {z y : Pt} (h : HasSum (term A z) y) :
    HasSum (fun n => series A n (fun _ => z)) y := by
  apply (pair.hasSum_iff.mpr h).sigma
  intro n
  rw [diagonal]
  exact hasSum_fintype _

private theorem row_bound (A : Index → Pt) (n : ℕ) :
    ‖series A n‖ ≤ ∑ i : Fin (n+1), ‖A (pair ⟨n,i⟩)‖ := by
  unfold series
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  refine (norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_mkPiRing]
  have hp (i : Fin 2) : ‖proj i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact norm_le_pi_norm z i
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
    (fun (j : Fin n) _ => norm_nonneg (proj (slot i.val j.val))) (fun j _ => hp _))

theorem Majorant.rows (h : Majorant A r C) (hr : 0 ≤ r) (s : Finset ℕ) :
    ∑ n ∈ s, r^n * ‖series A n‖ ≤ C := by
  have hb := h ((s.sigma (fun n => (univ : Finset (Fin (n+1))))).image pair)
  rw [sum_image pair.injective.injOn,sum_sigma] at hb
  refine le_trans (sum_le_sum fun n _ => ?_) hb
  refine (mul_le_mul_of_nonneg_left (row_bound A n) (pow_nonneg hr n)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [pair_apply,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]

theorem Majorant.onBall (h : Majorant A r C) (hr : 0 < r)
    (hf : ∀ z, ‖z‖ ≤ r → HasSum (term A z) (F z)) :
    HasFPowerSeriesOnBall F (series A) 0 (ENNReal.ofReal r) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
  refine ⟨(series A).le_radius_of_bound C ?_,ENNReal.coe_pos.mpr hr,?_⟩
  · intro n
    change ‖series A n‖ * r ^ n ≤ C
    simpa [mul_comm] using h.rows hr.le {n}
  · intro z hz
    rw [zero_add]
    apply grouped (hf z ?_)
    rw [mem_eball_zero_iff,enorm_lt_coe] at hz
    exact hz.le

theorem Majorant.expansion (h : Majorant A r C) (hr : 0 < r)
    (hf : ∀ z, ‖z‖ ≤ r → HasSum (term A z) (F z)) :
    HasFPowerSeriesAt F (series A) 0 := (h.onBall hr hf).hasFPowerSeriesAt

theorem Majorant.remainder (h : Majorant A r C) (hr : 0 < r)
    {z y : Pt} (hz : ‖z‖ ≤ r) (hf : HasSum (term A z) y) (m : ℕ) :
    ‖y - (series A).partialSum m z‖ ≤ (‖z‖ / r)^m * C := by
  apply le_of_tendsto (((grouped hf).tendsto_sum_nat.sub_const _).norm)
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [FormalMultilinearSeries.partialSum,← sum_Ico_eq_sub _ hn]
  refine (norm_sum_le ..).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (h.rows hr.le (Ico m n)) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have he := pow_le_pow_of_le_one (show 0 ≤ ‖z‖ / r by positivity)
    ((div_le_one hr).mpr hz) (mem_Ico.mp hi).1
  refine ((series A i).le_opNorm (fun _ => z)).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  calc
    _ = (‖z‖ / r)^i * (r^i * ‖series A i‖) := by rw [div_pow];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

end Plane.AlgebraicSeries
