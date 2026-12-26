import Plane.AlgebraicSeriesDisk

/-!
# Geometric bounds without supplied Taylor tails

A single integer n+1 serves as both the scale and the base of a
coefficient bound. On the polydisk of radius 1/(8(n+1)²) all positive
degrees together contribute at most one to the absolute sum.
-/
noncomputable section
namespace Plane.AlgebraicSeries.Guess
open Euler.Net ChooseRay Finset Filter Topology

structure Untailed (g : Isolates.Graph) (e : ℕ) (A : Index → Pt) (F : Pt → Pt) : Prop
    extends Coefficients g e A where
  zero : F 0 = 0
  represents : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term A z) (F z)

def scale (n : ℕ) := 8*(n+1)*(n+1)-1

def Good (A : Index → Pt) (n : ℕ) :=
  ∀ i : Index, ‖A i‖ ≤ ((n:ℝ)+1) * ((n:ℝ)+1)^(i.1+i.2)

variable {A : Index → Pt} {F : Pt → Pt} {g : Isolates.Graph} {n e : ℕ}

theorem Untailed.exists_good (h : Untailed g e A F) : ∃ n, Good A n := by
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp h.represents
  obtain ⟨R,hR⟩ := exists_nat_one_div_lt hr
  let z : Pt := ![rad R,rad R]
  have hz : dist z 0 < r := by
    rw [dist_zero_right]
    simpa [z,norm_point,abs_of_pos (rad_pos R)] using (show rad R < r from hR)
  have hs := (hf hz).summable.norm
  obtain ⟨M,hM⟩ := exists_nat_gt (∑' i, ‖term A z i‖)
  let m := max M R
  refine ⟨m,fun i => ?_⟩
  have h₁ := hs.le_tsum i (fun j _ => norm_nonneg _)
  have h₂ : ‖term A z i‖ ≤ (m:ℝ)+1 :=
    (h₁.trans hM.le).trans ((Nat.cast_le.mpr (le_max_left ..)).trans (le_add_of_nonneg_right zero_le_one))
  have hh : ‖term A z i‖ = ‖A i‖ / ((R:ℝ)+1)^(i.1+i.2) := by
    rw [term,norm_smul,Real.norm_of_nonneg (by
      simp only [z,Matrix.cons_val_zero,Matrix.cons_val_one]
      exact mul_nonneg (pow_nonneg (rad_pos R).le _) (pow_nonneg (rad_pos R).le _))]
    change rad R ^ i.1 * rad R ^ i.2 * ‖A i‖ = _
    rw [← pow_add,rad,one_div_pow,div_mul_eq_mul_div,one_mul]
  rw [hh,div_le_iff₀ (by positivity)] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (le_max_right M R)) _) _) (by positivity))

private theorem sum_geom (s : Finset ℕ) : ∑ i ∈ s, (1/2:ℝ)^i ≤ 2 := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).sum_le_tsum s (fun i _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hs
  norm_num at hs
  exact hs

private theorem product_geom (s : Finset Index) : ∑ i ∈ s, (1/2:ℝ)^(i.1+i.2) ≤ 4 := by
  have h : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) :=
    fun i hi => mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩
  refine (sum_le_sum_of_subset_of_nonneg h (by intros;positivity)).trans ?_
  rw [sum_product]
  simp only [pow_add,← mul_sum,← sum_mul]
  exact (mul_le_mul (sum_geom _) (sum_geom _) (by positivity) (by norm_num)).trans_eq (by norm_num)

private theorem weight (n k : ℕ) (hk : 1 ≤ k) :
    rad (scale n)^k * (((n:ℝ)+1) * ((n:ℝ)+1)^k) ≤ 1/4 * (1/2:ℝ)^k := by
  have he : rad (scale n) * ((n:ℝ)+1) = 1 / (8 * ((n:ℝ)+1)) := by
    have hh : scale n + 1 = 8*(n+1)*(n+1) := Nat.sub_add_cancel (by exact Nat.succ_le_iff.mpr (by positivity))
    rw [rad,← Nat.cast_one (R := ℝ),← Nat.cast_add,hh]
    push_cast
    field_simp
  rw [mul_left_comm,← mul_pow,he]
  have hb : (n:ℝ)+1 ≤ ((n:ℝ)+1)^k :=
    le_self_pow₀ (by simp) (by omega)
  have ht : (1/4:ℝ)^k ≤ 1/4 := by
    simpa using pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num) hk
  calc
    _ ≤ ((n:ℝ)+1)^k * (1/(8*((n:ℝ)+1)))^k :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (1/4:ℝ)^k * (1/2:ℝ)^k := by
      rw [← mul_pow,← mul_pow]
      congr 1
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)

theorem Good.tail (h : Good A n) : Tail A (scale n) 1 := by
  intro s hs
  have hr := rad_pos (scale n)
  refine (sum_le_sum (fun i hi => (mul_le_mul_of_nonneg_left (h i)
    (pow_nonneg hr.le _)).trans (weight n _ (hs i hi)))).trans ?_
  rw [← mul_sum]
  linarith [product_geom s]

theorem Good.summable (h : Good A n) (hc : Coefficients g e A)
    {z : Pt} (hz : ‖z‖ ≤ rad (scale n)) : Summable (term A z) := by
  obtain ⟨M,hM⟩ := hc.box 1
  have hb := hc.majorant hM h.tail
  refine summable_norm_iff.mp (summable_of_sum_le (c := (↑(1*1*M+1:ℕ):ℝ)) (fun _ => norm_nonneg _) (fun s => ?_))
  refine (sum_le_sum (fun i _ => ?_)).trans (hb s)
  have ha : |z 0 ^ i.1 * z 1 ^ i.2| ≤ rad (scale n) ^ (i.1+i.2) := by
    simpa only [Series.mono,Series.degree,Nat.unpair_pair] using
      Series.abs_mono (Nat.pair i.1 i.2) hz
  rw [term,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

end Plane.AlgebraicSeries.Guess
