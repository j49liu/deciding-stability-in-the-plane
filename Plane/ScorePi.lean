import Plane.ScoreInvariant

/-!
# Primitive recursive rational enclosures of π

The pair stores numerator and denominator without cancellation. Each
step adds the next pair of terms in the Leibniz expansion for π.
-/
noncomputable section
namespace Plane.Escape.Heights
open Real Set Filter Topology Finset

def step (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1*((4*k+1)*(4*k+3))+8*p.2,p.2*((4*k+1)*(4*k+3)))

def approx : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | k+1 => step k (approx k)

theorem approx_primrec : Primrec approx := by
  have hm : Primrec (fun k : ℕ => (4*k+1)*(4*k+3)) :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id) (.const _))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id) (.const _))
  have hs : Primrec₂ (fun _ : ℕ => fun p : ℕ × (ℕ × ℕ) => step p.1 p.2) := by
    change Primrec (fun p : ℕ × (ℕ × (ℕ × ℕ)) => step p.2.1 p.2.2)
    have hk := hm.comp (Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × (ℕ × ℕ))))
    exact (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp .snd)) hk)
      (Primrec.nat_mul.comp (.const _) (Primrec.snd.comp (Primrec.snd.comp .snd)))).pair
      (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.snd.comp .snd)) hk)
  have h : Primrec₂ (fun _ : ℕ => approx) := by
    apply (Primrec.nat_rec (f := fun _ : ℕ => (0,1)) (.const _) hs).of_eq
    intro _ n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (step n) ih
  exact h.comp (.const 0) .id

theorem denominator_pos (k : ℕ) : 0 < (approx k).2 := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k hk =>
    simp only [approx,step]
    positivity

def lower (k : ℕ) := ((approx k).1 : ℝ)/(approx k).2

theorem lower_eq (k : ℕ) : lower k = 4*∑ i ∈ range (2*k), (-1 : ℝ)^i*(1/(2*i+1)) := by
  induction k with
  | zero => simp [lower,approx]
  | succ k hk =>
    have hd : 0 < ((approx k).2 : ℝ) := by exact_mod_cast denominator_pos k
    rw [show 2*(k+1) = 2*k+1+1 by omega,sum_range_succ,sum_range_succ,
      mul_add,mul_add,← hk,pow_succ,pow_mul]
    simp only [lower,approx,step]
    push_cast
    norm_num
    field_simp
    ring

theorem enclosure (k : ℕ) : lower k ≤ π ∧ π ≤ lower k + 4/(4*k+1) := by
  have ht : Tendsto (fun m => ∑ i ∈ range m, (-1 : ℝ)^i*(1/(2*i+1))) atTop (𝓝 (π/4)) := by
    simpa only [← mul_div_assoc,mul_one] using tendsto_sum_pi_div_four
  have ha : Antitone (fun i : ℕ => (1 : ℝ)/(2*i+1)) := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hl := ha.alternating_series_le_tendsto ht k
  have hu := ha.tendsto_le_alternating_series ht k
  rw [sum_range_succ,pow_mul] at hu
  push_cast at hu
  norm_num at hu
  rw [lower_eq]
  rw [show 4*(k:ℝ)+1 = 2*(2*k)+1 by ring]
  simp only [div_eq_mul_inv,one_mul] at hu hl ⊢
  constructor <;> linarith

end Plane.Escape.Heights
