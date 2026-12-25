import Plane.LastSign
import Plane.TaylorTail

/-! # An absolute tail estimate independent of the unknown number of changes -/
noncomputable section
namespace Plane.Horizontal

def limitDegree (R p : ℕ) := 2 * Taylor.cutoff R p + 2

theorem limit_pr : Primrec₂ limitDegree :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) (Taylor.cutoff_pr.comp .fst .snd))
    (.const _)

variable (g : ℕ → Bool) (r : ℕ → ℕ)

theorem term_bound {R p t : ℕ} {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (ht : limitDegree R p ≤ a t + b r t) :
    ‖(scalar g r t:ℂ) * x^a t * y^b r t‖ ≤ 1 / (2:ℝ)^(p+t+1) := by
  have hk : Taylor.cutoff R (p+t+1) ≤ a t + b r t := by
    unfold limitDegree Taylor.cutoff a b at *
    omega
  have hh := Taylor.monomial hk (s := (R:ℂ)) (by simp)
  have he : ‖(scalar g r t:ℂ)‖ = 1 / ((a t + b r t).factorial : ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs,scalar,abs_div]
    split <;> simp
  rw [norm_mul,norm_mul,norm_pow,norm_pow,he]
  rw [norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast,pow_add] at hh
  refine le_trans ?_ hh
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
  gcongr

theorem absolute_tail (s : Finset ℕ) {R p : ℕ} {x y : ℂ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ∑ t ∈ s with limitDegree R p ≤ a t + b r t,
      ‖(scalar g r t:ℂ) * x^a t * y^b r t‖ ≤ 1 / (2:ℝ)^p := by
  let u (n : ℕ) := 1 / (2:ℝ)^(p+n+1)
  have hh : HasSum u (1/(2:ℝ)^p) := by
    have he := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left (1/(2:ℝ)^(p+1))
    convert! he using 1
    · funext n
      unfold u
      rw [pow_add,pow_add,pow_add,div_pow,one_pow,pow_one]
      field_simp
    · rw [pow_succ]
      field_simp
      ring
  refine (Finset.sum_le_sum (g := u) fun i hi =>
    term_bound g r hx hy (Finset.mem_filter.mp hi).2).trans ?_
  rw [← hh.tsum_eq]
  exact hh.summable.sum_le_tsum _ (fun i _ => by unfold u; positivity)

end Plane.Horizontal
