import Mathlib

/-!
# Effective absolute Taylor tails

A natural majorant on the doubled disk gives a uniform summable bound
on the smaller disk. The cutoff uses only addition after evaluation of
the majorant. The geometric estimate also applies to a bound 2^M.
-/

noncomputable section
namespace Plane.Return.Tail
open Filter Topology

def coeff (f : ℂ → ℂ) (k : ℕ) : ℂ := (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0

def cutoff (M p : ℕ) := M + p + 1

theorem cutoff_pr : Primrec₂ cutoff :=
  Primrec.succ.comp (Primrec.nat_add.comp .fst .snd)

variable {f : ℂ → ℂ} {R : ℝ} {M p N : ℕ}

theorem hasSum (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun k => coeff f k * z^k) (f z) := by
  convert! Complex.hasSum_taylorSeries_of_entire hf 0 z using 1
  funext k
  simp only [coeff,smul_eq_mul,sub_zero]
  ring

theorem cauchy (hf : Differentiable ℂ f) (hR : 0 < R)
    {C : ℝ} (hC : ∀ z : ℂ, ‖z‖ ≤ 2*R → ‖f z‖ ≤ C) (k : ℕ) :
    ‖coeff f k‖ * R^k ≤ C * (1/2 : ℝ)^k := by
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) (C := C) k (show 0 < 2*R by positivity) hf.diffContOnCl
    (fun z hz => hC z (by simpa [Metric.mem_sphere] using (Metric.mem_sphere.mp hz).le))
  rw [coeff,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * C / (2*R)^k) * R^k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
    _ = _ := by
      have hk : 0 < (k.factorial : ℝ) := by positivity
      rw [div_pow,one_pow,mul_pow]
      field_simp

theorem geometric (hn : cutoff M p ≤ N) :
    (2 : ℝ)^M * (1/2 : ℝ)^N * 2 ≤ 1 / (2:ℝ)^p := by
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [mul_right_comm,← pow_add,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by unfold cutoff at hn; omega)

theorem majorant_tail (hf : Differentiable ℂ f) (hR : 0 < R)
    (hC : ∀ z : ℂ, ‖z‖ ≤ 2*R → ‖f z‖ ≤ (2:ℝ)^M) (hn : cutoff M p ≤ N) :
    Summable (fun k => ‖coeff f (k+N)‖ * R^(k+N)) ∧
    (∑' k, ‖coeff f (k+N)‖ * R^(k+N)) ≤ 1 / (2:ℝ)^p := by
  let B := (2:ℝ)^M * (1/2 : ℝ)^N
  have hg : Summable (fun k : ℕ => B * (1/2 : ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B
  have he (k : ℕ) : ‖coeff f (k+N)‖ * R^(k+N) ≤ B * (1/2 : ℝ)^k := by
    refine (cauchy hf hR hC (k+N)).trans_eq ?_
    unfold B
    rw [pow_add]
    ring
  have hs := Summable.of_nonneg_of_le (fun k => by positivity) he hg
  refine ⟨hs,(hs.tsum_le_tsum he hg).trans ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show ((1:ℝ) - 1/2)⁻¹ = 2 by norm_num]
  exact geometric hn

theorem absolute_tail (hf : Differentiable ℂ f) (hR : 0 < R)
    (hM : ∀ z : ℂ, ‖z‖ ≤ 2*R → ‖f z‖ ≤ M) (hn : cutoff M p ≤ N) :
    Summable (fun k => ‖coeff f (k+N)‖ * R^(k+N)) ∧
    (∑' k, ‖coeff f (k+N)‖ * R^(k+N)) ≤ 1 / (2:ℝ)^p :=
  majorant_tail hf hR (fun z hz => (hM z hz).trans
    (by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le)) hn

theorem disk_of_majorant (hf : Differentiable ℂ f) (hR : 0 < R)
    (hM : ∀ z : ℂ, ‖z‖ ≤ 2*R → ‖f z‖ ≤ (2:ℝ)^M) (hn : cutoff M p ≤ N) {z : ℂ} (hz : ‖z‖ ≤ R) :
    Summable (fun k => ‖coeff f (k+N) * z^(k+N)‖) ∧
    (∑' k, ‖coeff f (k+N) * z^(k+N)‖) ≤ 1 / (2:ℝ)^p ∧
    ‖f z - ∑ k ∈ Finset.range N, coeff f k * z^k‖ ≤ 1 / (2:ℝ)^p := by
  obtain ⟨hs,hb⟩ := majorant_tail hf hR hM hn
  have hl (k : ℕ) : ‖coeff f (k+N) * z^(k+N)‖ ≤ ‖coeff f (k+N)‖ * R^(k+N) := by
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)
  have hs' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hl hs
  have hb' := (hs'.tsum_le_tsum hl hs).trans hb
  refine ⟨hs',hb',?_⟩
  have hsum := hasSum hf z
  rw [← hsum.tsum_eq,← hsum.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hs').trans hb'

theorem disk_tail (hf : Differentiable ℂ f) (hR : 0 < R)
    (hM : ∀ z : ℂ, ‖z‖ ≤ 2*R → ‖f z‖ ≤ M) (hn : cutoff M p ≤ N) {z : ℂ} (hz : ‖z‖ ≤ R) :
    Summable (fun k => ‖coeff f (k+N) * z^(k+N)‖) ∧
    (∑' k, ‖coeff f (k+N) * z^(k+N)‖) ≤ 1 / (2:ℝ)^p ∧
    ‖f z - ∑ k ∈ Finset.range N, coeff f k * z^k‖ ≤ 1 / (2:ℝ)^p :=
  disk_of_majorant hf hR (fun z h => (hM z h).trans
    (by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le)) hn hz

end Plane.Return.Tail
