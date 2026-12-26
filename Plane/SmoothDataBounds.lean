import Plane.SmoothData

/-! # From six tables at precision one to speed and Lipschitz bounds -/
noncomputable section
namespace Plane.Approx.Data
open Euler Euler.Net Metric
open scoped ContDiff

def limit (s : Fin 2 → Source) (e R M : ℕ) : Prop :=
  ∃ n, M = 2 * (n + 1) ∧ small (s 0) e (R+1) n ∧ small (s 1) e (R+1) n

theorem limit_re (s : Fin 2 → Source) :
    REPred (fun p : ℕ × ℕ × ℕ => limit s p.1 p.2.1 p.2.2) := by
  unfold limit
  apply enum_exists
  have he := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ))
  have hr := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ))
  have hR := Primrec.succ.comp (Primrec.fst.comp hr)
  exact both (Primrec.eq.comp (Primrec.snd.comp hr)
    (Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp .snd))).computablePred.to_re
    (both (small_re _ he hR .snd) (small_re _ he hR .snd))

theorem Good.lip {s : Source} {e r n : ℕ} {f : Pt → ℝ}
    (h : Good s e f) (hd : Differentiable ℝ f) (hs : small s e r n)
    {x y : Pt} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |f x - f y| ≤ (2*((n:ℝ) + 1)) * ‖x-y‖ := by
  have hb (z : Pt) (hz : z ∈ closedBall (0:Pt) (r:ℝ)) :
      ‖fderiv ℝ f z‖ ≤ 2*((n:ℝ) + 1) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    have hb (b : Bool) : ‖u (if b then 1 else 0) • fderiv ℝ f z (axis b)‖ ≤
        (n + (1:ℝ)) * ‖u‖ := by
      rw [norm_smul,mul_comm]
      have hv : caps s [b] e r n := by cases b; exact hs.2.1; exact hs.2.2
      exact mul_le_mul (h.bound hv (mem_closedBall_zero_iff.mp hz))
        (norm_le_pi_norm u _) (norm_nonneg _) (by positivity)
    have he : u = u 0 • axis false + u 1 • axis true := by
      funext i
      fin_cases i <;> simp [axis]
    calc
      _ = ‖u 0 • fderiv ℝ f z (axis false) + u 1 • fderiv ℝ f z (axis true)‖ := by
        rw [← map_smul,← map_smul,← map_add,← he]
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add (hb false) (hb true)).trans (by ring_nf; exact le_rfl))
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) hb (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)

theorem limits {s : Fin 2 → Source} {e : ℕ} {F : Pt → Pt}
    (h : ∀ i, Good (s i) e (fun x => F x i))
    (hd : ∀ i, Differentiable ℝ (fun x => F x i)) (R : ℕ) :
    (∃ M, limit s e R M) ∧ ∀ M, limit s e R M → Euler.Bounds F R M := by
  constructor
  · obtain ⟨n,h₀,h₁⟩ := ((h 0).small_eventually (R+1) |>.and
      ((h 1).small_eventually (R+1))).exists
    exact ⟨_,n,rfl,h₀,h₁⟩
  rintro _ ⟨n,rfl,h₀,h₁⟩
  have hu (i : Fin 2) : small (s i) e (R+1) n := by fin_cases i; exact h₀; exact h₁
  constructor
  · intro x hx
    rw [norm_point]
    have ht (i : Fin 2) : |F x i| ≤ ((2 * (n + 1) : ℕ):ℝ) := by
      refine ((h i).bound (hu i).1 (x := x) (by simpa using hx)).trans ?_
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact max_le (ht 0) (ht 1)
  · intro x y hx hy
    rw [norm_point (F x - F y)]
    push_cast
    have ht (i : Fin 2) := (h i).lip (hd i) (hu i) (x := x) (y := y)
      (by simpa using hx) (by simpa using hy)
    exact max_le (ht 0) (ht 1)

end Plane.Approx.Data
