import Plane.NetRoutines
import Plane.ScoreSyntax

/-!
# Primitive recursive speed and Lipschitz bounds for sine formulas

We propagate a joint bound on values and differences over the closed
ball by induction on the formula. Both terms in the difference of two
products contribute the same bound.
-/
noncomputable section
namespace Plane.Euler.Net

def ScalarBounds (f : ℕ → Pt → ℝ) (M : ℕ × ℕ → ℕ) : Prop :=
  ∀ (e R : ℕ) (x y : Pt), ‖x‖ ≤ (R:ℝ)+1 → ‖y‖ ≤ (R:ℝ)+1 →
    |f e x| ≤ M (e,R) ∧ |f e x - f e y| ≤ M (e,R) * ‖x-y‖

theorem sine_scalar_bound {f : ℕ → Pt → ℝ} (h : Sine f) :
    ∃ M, Primrec M ∧ ScalarBounds f M := by
  induction h with
  | const z =>
    obtain ⟨k,hk⟩ := exists_nat_gt |(z : ℝ)|
    refine ⟨fun _ => k,.const _,?_⟩
    intro e R x y hx hy
    simp only [sub_self,abs_zero]
    exact ⟨hk.le,by positivity⟩
  | param =>
    refine ⟨Prod.fst,.fst,?_⟩
    intro e R x y hx hy
    simp only [sub_self,abs_zero,abs_of_nonneg (Nat.cast_nonneg e : (0:ℝ) ≤ e)]
    exact ⟨le_rfl,by positivity⟩
  | coord i =>
    refine ⟨fun p => p.2+1,Primrec.succ.comp .snd,?_⟩
    intro e R x y hx hy
    simp only [Nat.cast_add,Nat.cast_one,← Real.norm_eq_abs]
    exact ⟨(norm_le_pi_norm x i).trans hx,
      (norm_le_pi_norm (x-y) i).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))⟩
  | add _ _ ih ig =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨N,hN,hn⟩ := ig
    refine ⟨_,Primrec.nat_add.comp hM hN,?_⟩
    intro e R x y hx hy
    obtain ⟨u,v⟩ := hm e R x y hx hy
    obtain ⟨a,b⟩ := hn e R x y hx hy
    rw [Nat.cast_add,add_sub_add_comm,add_mul]
    exact ⟨(abs_add_le ..).trans (add_le_add u a),(abs_add_le ..).trans (add_le_add v b)⟩
  | @mul f g _ _ ih ig =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨N,hN,hn⟩ := ig
    have hp := Primrec.nat_mul.comp hM hN
    refine ⟨_,Primrec.nat_add.comp hp hp,?_⟩
    intro e R x y hx hy
    obtain ⟨u,v⟩ := hm e R x y hx hy
    obtain ⟨a,b⟩ := hn e R x y hx hy
    have a' := (hn e R y x hy hx).1
    rw [Nat.cast_add,Nat.cast_mul]
    constructor
    · rw [abs_mul]
      exact (mul_le_mul u a (abs_nonneg _) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [show f e x * g e x - f e y * g e y =
          f e x * (g e x - g e y) + (f e x - f e y) * g e y by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_mul u b (abs_nonneg _) (by positivity))
        (mul_le_mul v a' (abs_nonneg _) (by positivity))).trans_eq (by ring)
  | sin _ _ ih =>
    obtain ⟨M,hM,hm⟩ := ih
    refine ⟨_,Primrec.succ.comp hM,?_⟩
    intro e R x y hx hy
    rw [Nat.cast_succ]
    exact ⟨(Real.abs_sin_le_one _).trans (by simp),
      (Real.abs_sin_sub_sin_le _ _).trans (((hm e R x y hx hy).2).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))⟩

theorem sine_bound {F : ℕ → Pt → Pt} (h : ∀ i, Sine (fun e z => F e z i)) :
    ∃ M : ℕ × ℕ → ℕ, Primrec M ∧ ∀ e R, Bounds (F e) R (M (e,R)) := by
  obtain ⟨M,hM,hm⟩ := sine_scalar_bound (h 0)
  obtain ⟨N,hN,hn⟩ := sine_scalar_bound (h 1)
  refine ⟨_,Primrec.nat_add.comp hM hN,?_⟩
  intro e R
  have ha : (M (e,R) : ℝ) ≤ ↑(M (e,R) + N (e,R)) := by exact_mod_cast Nat.le_add_right ..
  have hb : (N (e,R) : ℝ) ≤ ↑(M (e,R) + N (e,R)) := by exact_mod_cast Nat.le_add_left ..
  constructor
  · intro x hx
    rw [norm_point]
    exact max_le ((hm e R x x hx hx).1.trans ha) ((hn e R x x hx hx).1.trans hb)
  · intro x y hx hy
    rw [norm_point]
    exact max_le ((hm e R x y hx hy).2.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
      ((hn e R x y hx hy).2.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))

end Plane.Euler.Net
