import Plane.FocalSeries

/-! # Exact tests of homogeneous polynomial identities on a finite grid -/
noncomputable section
namespace Plane.Focal
open Polynomial Filter Topology

variable {α : Type} {A : Subalgebra ℚ (α → ℝ)} {H : Scalar α} {n : ℕ}

def line (x : ℝ) : ℂ := ⟨1,x⟩

private theorem Form.poly (h : Form A n H) (a : α) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t : ℝ, p.eval t = H a (line t) := by
  induction h with
  | zero => exact ⟨0,by simp,by simp⟩
  | @term c hc i j =>
    exact ⟨C (c a) * X^j,(natDegree_C_mul_le _ _).trans
      ((natDegree_X_pow_le j).trans (Nat.le_add_left j i)),by simp [scale,mon,line]⟩
  | add _ _ ih ik =>
    obtain ⟨p,hp,he⟩ := ih
    obtain ⟨q,hq,hf⟩ := ik
    exact ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),by simp [he,hf]⟩

theorem Form.samples (h : Form A n H) (a : α)
    (hz : ∀ k : ℕ, k < n+1 → H a (line k) = 0) : ∀ z, H a z = 0 := by
  obtain ⟨p,hp,he⟩ := h.poly a
  have heq : p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := fun i : Fin (n+1) => (i.val:ℝ))
    (fun i j hij => Fin.ext (Nat.cast_injective hij))
    (fun i => (he _).trans (hz _ i.isLt)) (by simpa using Nat.lt_succ_of_le hp)
  have hv (z : ℂ) (hn : z.re ≠ 0) : H a z = 0 := by
    have hv' : z.re • line (z.im / z.re) = z := by
      apply Complex.ext <;> simp [line,mul_div_cancel₀ _ hn]
    calc
      H a z = H a (z.re • line (z.im / z.re)) := by rw [hv']
      _ = 0 := by rw [h.homogeneous,← he,heq,eval_zero,mul_zero]
  intro z
  by_cases hn : z.re = 0
  · have ht : Tendsto (fun r : ℝ => (r:ℂ)+z) (𝓝[>] 0) (𝓝 z) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0:ℝ))).add_const z
        |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    apply tendsto_nhds_unique ((h.diff a z).continuousAt.tendsto.comp ht)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hv _ (by simpa [hn] using (show 0 < r from hr).ne')).symm
  exact hv z hn

theorem Form.radial_even (A : Subalgebra ℚ (α → ℝ)) (k : ℕ) :
    Form A (2*k) (radial (2*k)) := by
  induction k with
  | zero =>
    convert Form.mono A 0 0 using 1
    funext a z; simp [mon,radial]
  | succ k ih =>
    have hh := ih.mul (Form.radius A)
    rw [← Nat.mul_succ] at hh
    convert hh using 1
    funext a z; simp [radial,rad_eq,Nat.mul_succ,pow_add]

end Plane.Focal
