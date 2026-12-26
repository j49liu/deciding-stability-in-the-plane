import Plane.CubeSineTree

/-! # Uniform speed and Lipschitz bounds from tree codes -/
noncomputable section
namespace Plane.Euler.Cube.SineCode

variable {n : ℕ}

def size : Rules ℕ ℕ where
  const k := k
  coord R _ := R+1
  add a b := a+b
  mul a b := a*b + a*b
  sin _ a := a+1

theorem size_pr : Primrec₂ size.run :=
  size.prim .id (Primrec.succ.comp .fst).to₂ .nat_add
    (Primrec.nat_add.comp (Primrec.nat_mul.comp .fst .snd)
      (Primrec.nat_mul.comp .fst .snd)).to₂ (Primrec.succ.comp .snd).to₂

private theorem int_le (z : ℤ) : |(z:ℝ)| ≤ (Encodable.encode z : ℝ) := by
  cases z with
  | ofNat n =>
    change |((Int.ofNat n:ℤ):ℝ)| ≤ ((2*n:ℕ):ℝ)
    simp
    linarith
  | negSucc n =>
    change |((Int.negSucc n:ℤ):ℝ)| ≤ ((2*n+1:ℕ):ℝ)
    simp
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    linarith

theorem size_bound (a : Expr n) (R : ℕ) :
    ∀ x y : V n, ‖x‖ ≤ (R:ℝ)+1 → ‖y‖ ≤ (R:ℝ)+1 →
      |a.eval x| ≤ size.run R a.code ∧
      |a.eval x - a.eval y| ≤ size.run R a.code * ‖x-y‖ := by
  induction a with
  | const z =>
    intro x y _ _
    rw [Rules.run_const]
    simp only [Expr.eval,sub_self,abs_zero]
    exact ⟨int_le z,by positivity⟩
  | coord i =>
    intro x y hx _
    rw [Rules.run_coord]
    change |x i| ≤ ((R+1:ℕ):ℝ) ∧ |x i - y i| ≤ ((R+1:ℕ):ℝ) * ‖x-y‖
    simp only [Nat.cast_add,Nat.cast_one,← Real.norm_eq_abs]
    exact ⟨(norm_le_pi_norm x i).trans hx,
      (norm_le_pi_norm (x-y) i).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))⟩
  | add a b ha hb =>
    intro x y hx hy
    obtain ⟨u,v⟩ := ha x y hx hy
    obtain ⟨c,d⟩ := hb x y hx hy
    rw [Rules.run_add]
    simp only [show size.add = Nat.add from rfl, Nat.add_eq, Expr.eval,
      Nat.cast_add,add_sub_add_comm,add_mul]
    exact ⟨(abs_add_le ..).trans (add_le_add u c),(abs_add_le ..).trans (add_le_add v d)⟩
  | mul a b ha hb =>
    intro x y hx hy
    obtain ⟨u,v⟩ := ha x y hx hy
    obtain ⟨c,d⟩ := hb x y hx hy
    have c' := (hb y x hy hx).1
    rw [Rules.run_mul]
    simp only [show size.mul = (fun a b => a*b+a*b) from rfl,Expr.eval,Nat.cast_add,Nat.cast_mul]
    constructor
    · rw [abs_mul]
      exact (mul_le_mul u c (abs_nonneg _) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    rw [show a.eval x * b.eval x - a.eval y * b.eval y =
          a.eval x * (b.eval x - b.eval y) + (a.eval x - a.eval y) * b.eval y by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul u d (abs_nonneg _) (by positivity))
      (mul_le_mul v c' (abs_nonneg _) (by positivity))).trans_eq (by ring)
  | sin a ha =>
    intro x y hx hy
    rw [Rules.run_sin]
    simp only [show size.sin = (fun _ a => a+1) from rfl,Expr.eval,Nat.cast_add,Nat.cast_one]
    exact ⟨(Real.abs_sin_le_one _).trans (by simp),
      (Real.abs_sin_sub_sin_le _ _).trans (((ha x y hx hy).2).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))⟩

def cap (n e R m : ℕ) : Prop := ∀ j, size.run R (read n e j) ≤ m

theorem cap_re (n : ℕ) : REPred (fun q : ℕ × ℕ × ℕ => cap n q.1 q.2.1 q.2.2) := by
  apply all_re
  intro j
  exact (Primrec.nat_le.comp (size_pr.comp (Primrec.fst.comp .snd)
    (Primrec.fin_app.comp ((read_pr n).comp .fst) (.const j))) (Primrec.snd.comp .snd)).computablePred.to_re

theorem cap_exists (n e R : ℕ) : ∃ m, cap n e R m :=
  ⟨∑ j, size.run R (read n e j),fun j => Finset.single_le_sum
    (f := fun i => size.run R (read n e i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)⟩

theorem cap_bounds (p : System n) {R m : ℕ} (h : cap n (code p) R m) :
    Bounds (field p) R m := by
  have hu (i : Fin n) : (size.run R (p i).code : ℝ) ≤ (m:ℝ) := by
    simpa only [read_code,Nat.cast_le] using h i
  constructor
  · intro x hx
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    exact ((size_bound _ _ _ _ hx hx).1.trans (hu i))
  intro x y hx hy
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  exact (size_bound (p i) R x y hx hy).2.trans (mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _))

end Plane.Euler.Cube.SineCode
