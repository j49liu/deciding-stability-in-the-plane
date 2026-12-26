import Plane.CubeData

/-! # The derivative tables bound the field and its Lipschitz constant on a cube -/
noncomputable section
namespace Plane.Euler.Cube.Data
open Metric

variable {n : ℕ}

def small (s : Source n) (e R N : ℕ) := caps s [] e R N ∧ ∀ i : Fin n, caps s [i] e R N

theorem small_re {α : Type} [Primcodable α] {e R N : α → ℕ}
    (s : Source n) (he : Primrec e) (hR : Primrec R) (hN : Primrec N) :
    REPred (fun a => small s (e a) (R a) (N a)) :=
  both (caps_re s [] he hR hN) (all_re (fun i => caps_re s [i] he hR hN))

theorem Good.small_eventually {s : Source n} {e : ℕ} {f : V n → ℝ}
    (h : Good s e f) (R : ℕ) : ∀ᶠ N in Filter.atTop, small s e R N :=
  (h.caps_eventually R []).and (Filter.eventually_all.mpr fun i => h.caps_eventually R [i])

def limit (s : Fin n → Source n) (e R M : ℕ) : Prop :=
  ∃ N, M = (n+1) * (N+1) ∧ ∀ i, small (s i) e (R+1) N

theorem limit_re (s : Fin n → Source n) :
    REPred (fun p : ℕ × ℕ × ℕ => limit s p.1 p.2.1 p.2.2) := by
  unfold limit
  apply enum_exists
  have he := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ))
  have hr := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ))
  have hR := Primrec.succ.comp (Primrec.fst.comp hr)
  exact both (Primrec.eq.comp (Primrec.snd.comp hr)
    (Primrec.nat_mul.comp (.const (n+1)) (Primrec.succ.comp .snd))).computablePred.to_re
    (all_re (fun i => small_re (s i) he hR .snd))

theorem Good.lip {s : Source n} {e r N : ℕ} {f : V n → ℝ}
    (h : Good s e f) (hd : Differentiable ℝ f) (hs : small s e r N)
    {x y : V n} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |f x - f y| ≤ (((n:ℝ) + 1)*((N:ℝ) + 1)) * ‖x-y‖ := by
  have hb (z : V n) (hz : z ∈ closedBall (0:V n) (r:ℝ)) :
      ‖fderiv ℝ f z‖ ≤ ((n:ℝ) + 1)*((N:ℝ) + 1) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    have hb (i : Fin n) : ‖u i • fderiv ℝ f z (axis i)‖ ≤ (N + (1:ℝ)) * ‖u‖ := by
      rw [norm_smul,mul_comm]
      exact mul_le_mul (h.bound (hs.2 i) (mem_closedBall_zero_iff.mp hz))
        (norm_le_pi_norm u _) (norm_nonneg _) (by positivity)
    have he : (∑ i, u i • axis i) = u := by
      funext j
      simp [Finset.sum_apply,axis,Pi.single_apply]
    calc
      _ = ‖∑ i, u i • fderiv ℝ f z (axis i)‖ := by
        simp only [← map_smul,← map_sum,he]
      _ ≤ ∑ _ : Fin n, ((N:ℝ)+1)*‖u‖ :=
        (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => hb i)
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) hb (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)

theorem limits {s : Fin n → Source n} {e : ℕ} {F : V n → V n}
    (h : ∀ i, Good (s i) e (fun x => F x i))
    (hd : ∀ i, Differentiable ℝ (fun x => F x i)) (R : ℕ) :
    (∃ M, limit s e R M) ∧ ∀ M, limit s e R M → Euler.Bounds F R M := by
  constructor
  · obtain ⟨N,hN⟩ := (Filter.eventually_all.mpr (fun i => (h i).small_eventually (R+1))).exists
    exact ⟨_,N,rfl,hN⟩
  rintro _ ⟨N,rfl,hN⟩
  constructor
  · intro x hx
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    refine ((h i).bound (hN i).1 (x := x) (by simpa using hx)).trans ?_
    push_cast
    exact le_mul_of_one_le_left (by positivity) (by simp)
  · intro x y hx hy
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    push_cast
    exact (h i).lip (hd i) (hN i) (x := x) (y := y) (by simpa using hx) (by simpa using hy)

end Plane.Euler.Cube.Data
