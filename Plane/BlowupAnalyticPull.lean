import Plane.BlowupJet

/-!
# Convergence after a centered point blow-up

Regroup the input into homogeneous rows. The binomial formula gives a
finite sum for each pulled-back row. Applying the same calculation to
the norms, with absolute values of the coordinates and slope, justifies
summing those rows in arbitrary order.
-/

noncomputable section
namespace Plane.BlowupJet
open Euler.Net AlgebraicSeries Finset Filter Topology

variable (s : Bool) (c : ℝ)

private def rows : Row ≃ Index :=
  if s then pair else pair.trans (Equiv.prodComm ℕ ℕ)

private theorem row_index (n : ℕ) (i : Fin (n+1)) :
    rows s ⟨n,i⟩ = source s n i := by cases s <;> rfl

private def mon (z : Pt) (p : Index) := z 0 ^ p.1 * z 1 ^ p.2

private theorem mon_chart (z : Pt) {n i : ℕ} (hi : i ≤ n) :
    mon (chart s c z) (source s n i) = z 0^n * (z 1+c)^i := by
  cases s <;> simp only [chart,source,mon,Bool.false_eq_true,ite_false,ite_true,
    Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow]
  · rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hi]
  · rw [mul_right_comm,← pow_add,Nat.add_sub_of_le hi]

private theorem binomial (z : Pt) {n i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ range (n+1), mon z (n,j) * ((i.choose j:ℝ)*c^(i-j)) =
      mon (chart s c z) (source s n i) := by
  rw [mon_chart s c z hi,add_pow,mul_sum]
  refine (sum_subset (range_mono (Nat.succ_le_succ hi)) ?_).symm.trans ?_
  · intro j _ hj
    have : i < j := by simp at hj;omega
    simp [Nat.choose_eq_zero_of_lt this]
  · refine sum_congr rfl (fun j _ => ?_)
    simp only [mon]
    ring

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def expanded (A : Index → E) (z : Pt) (p : Index) :=
  mon z p • ∑ i ∈ range (p.1+1), ((i.choose p.2:ℝ)*c^(i-p.2)) • A (source s p.1 i)

private def block (A : Index → E) (z : Pt) (n : ℕ) :=
  ∑ i ∈ range (n+1), mon (chart s c z) (source s n i) • A (source s n i)

private theorem block_sum {A : Index → E} {z : Pt} {y : E}
    (h : HasSum (fun p => mon (chart s c z) p • A p) y) :
    HasSum (block s c A z) y := by
  apply ((rows s).hasSum_iff.mpr h).sigma
  intro n
  simp only [Function.comp_apply,row_index,block]
  rw [← Fin.sum_univ_eq_sum_range]
  exact hasSum_fintype _

private theorem expanded_row (A : Index → E) (z : Pt) (n : ℕ) :
    HasSum (fun j => expanded s c A z (n,j)) (block s c A z n) := by
  have he : ∑ j ∈ range (n+1), expanded s c A z (n,j) = block s c A z n := by
    simp only [expanded,block,smul_sum,smul_smul]
    rw [sum_comm]
    refine sum_congr rfl (fun i hi => ?_)
    rw [← sum_smul,binomial s c z (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [← he]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have hj' := mem_range.not.mp hj
  unfold expanded
  rw [sum_eq_zero,smul_zero]
  intro i hi
  simp [Nat.choose_eq_zero_of_lt ((mem_range.mp hi).trans_le (not_lt.mp hj'))]

end

def absolute (z : Pt) : Pt := ![|z 0|,|z 1|]

private theorem mon_abs (z : Pt) (p : Index) :
    mon (absolute z) p = |mon z p| := by simp [mon,absolute,abs_mul,abs_pow]

private theorem abs_chart (z : Pt) (p : Index) : 0 ≤ mon (chart s |c| (absolute z)) p := by
  cases s <;> simp [mon,chart,absolute] <;> positivity

private theorem abs_expanded (A : Index → Pt) (z : Pt) (p : Index) :
    ‖term (pull s c A) z p‖ ≤ expanded s |c| (fun i => ‖A i‖) (absolute z) p := by
  change ‖expanded s c A z p‖ ≤ _
  rw [expanded,expanded,norm_smul,Real.norm_eq_abs,mon_abs,smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ?_) (abs_nonneg _)
  apply sum_le_sum
  intro i _
  simp [norm_smul]

theorem pull_summable {A : Index → Pt} {z : Pt}
    (h : Summable (term A (chart s |c| (absolute z)))) :
    Summable (term (pull s c A) z) := by
  let B := fun i => ‖A i‖
  have hn : 0 ≤ expanded s |c| B (absolute z) :=
    fun p => (norm_nonneg _).trans (abs_expanded s c A z p)
  have hs := h.norm.hasSum
  have hb := block_sum s |c| (A := B) (z := absolute z) (hs.congr_fun (by
    intro p
    change mon _ _ * ‖A p‖ = ‖mon _ _ • A p‖
    rw [norm_smul,Real.norm_of_nonneg (abs_chart s c z p)]))
  refine Summable.of_norm_bounded ?_ (abs_expanded s c A z)
  exact (summable_prod_of_nonneg hn).mpr
    ⟨fun n => (expanded_row s |c| B (absolute z) n).summable,
      hb.summable.congr fun n => (expanded_row s |c| B (absolute z) n).tsum_eq.symm⟩

theorem pull_sum {A : Index → Pt} {z y : Pt}
    (h : HasSum (term A (chart s c z)) y)
    (h' : Summable (term A (chart s |c| (absolute z)))) :
    HasSum (term (pull s c A) z) y := by
  have hs := pull_summable s c h'
  have hb := block_sum s c (A := A) (z := z) h
  rw [← hb.tsum_eq]
  have he : (∑' p, term (pull s c A) z p) = ∑' n, block s c A z n := by
    rw [hs.tsum_prod]
    exact tsum_congr fun n => (expanded_row s c A z n).tsum_eq
  exact he ▸ hs.hasSum

private theorem chart_small : Tendsto (chart s c) (𝓝 0) (𝓝 0) := by
  have he : chart s c 0 = 0 := by
    funext i
    cases s <;> fin_cases i <;> simp [chart]
  have hc : Continuous (chart s c) := by
    apply continuous_pi
    intro i
    cases s <;> fin_cases i <;> simp [chart] <;> fun_prop
  simpa only [he] using hc.continuousAt.tendsto (x := (0:Pt))

theorem pull_near {A : Index → Pt} {F : Pt → Pt}
    (h : ∀ᶠ z in 𝓝 (0:Pt), HasSum (term A z) (F z)) :
    ∀ᶠ z in 𝓝 (0:Pt), HasSum (term (pull s c A) z) (F (chart s c z)) := by
  have he : absolute 0 = 0 := by
    funext i
    fin_cases i <;> simp [absolute]
  have hc : Continuous absolute := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [absolute] <;> fun_prop
  have ht : Tendsto absolute (𝓝 0) (𝓝 0) := by
    simpa only [he] using hc.continuousAt.tendsto (x := (0:Pt))
  filter_upwards [(chart_small s c).eventually h,
    ((chart_small s |c|).comp ht).eventually h] with z hz hz'
  exact pull_sum s c hz hz'.summable

end Plane.BlowupJet
