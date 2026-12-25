import Plane.ScorePi

/-!
# Primitive recursive test heights

The small positive step 355 - 113π replaces a density argument.
An integer number of steps approximates j + 1/80. Taking the
quotient with a rational upper bound on the step gives a primitive
recursive sequence with a uniform error estimate.
-/
noncomputable section
namespace Plane.Escape.Heights
open Real
attribute [local irreducible] approx

opaque scale : {a : ℕ // 100000000000 ≤ a} := ⟨100000000000,le_rfl⟩

def k (j : ℕ) := scale.val*(j+1)

def den (j : ℕ) := 355*(approx (k j)).2 - 113*(approx (k j)).1

def q (j : ℕ) := (80*j+1)*(approx (k j)).2 / (80*den j)

def n (j : ℕ) := 113*q j
def b (j : ℕ) := 355*q j-j

theorem q_primrec : Primrec q := by
  have ha := approx_primrec.comp
    (show Primrec k from Primrec.nat_mul.comp (.const _) (Primrec.nat_add.comp .id (.const _)))
  have hd : Primrec den := Primrec.nat_sub.comp
    (Primrec.nat_mul.comp (.const _) (Primrec.snd.comp ha))
    (Primrec.nat_mul.comp (.const _) (Primrec.fst.comp ha))
  exact Primrec.nat_div.comp (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id) (.const _))
    (Primrec.snd.comp ha)) (Primrec.nat_mul.comp (.const _) hd)

theorem n_primrec : Primrec n := Primrec.nat_mul.comp (.const _) q_primrec

theorem b_primrec : Primrec b :=
  Primrec.nat_sub.comp (Primrec.nat_mul.comp (.const _) q_primrec) .id

def delta : ℝ := 355-113*π
def stepUpper (j : ℕ) : ℝ := 355-113*lower (k j)

theorem delta_bounds : 1/50000 < delta ∧ delta < 1/10000 := by
  unfold delta
  constructor <;> linarith [pi_gt_d20,pi_lt_d20]

theorem step_bounds (j : ℕ) :
    delta ≤ stepUpper j ∧ stepUpper j ≤ delta + 452/(4*(k j:ℝ)+1) := by
  obtain ⟨hl,hu⟩ := enclosure (k j)
  unfold delta stepUpper
  constructor
  · linarith
  · rw [show 452/(4*(k j:ℝ)+1) = 113*(4/(4*(k j:ℝ)+1)) by ring]
    linarith

theorem den_eq (j : ℕ) : (den j : ℝ) = stepUpper j * (approx (k j)).2 := by
  have hp : 0 < ((approx (k j)).2 : ℝ) := by exact_mod_cast denominator_pos _
  have he : 355*((approx (k j)).2 : ℝ) - 113*(approx (k j)).1 =
      stepUpper j * (approx (k j)).2 := by
    rw [stepUpper,lower]
    field_simp
  have hpos : 0 < stepUpper j := by linarith [delta_bounds.1,(step_bounds j).1]
  have h₁ := sub_pos.mp (he.symm ▸ mul_pos hpos hp :
    0 < 355*((approx (k j)).2 : ℝ) - 113*(approx (k j)).1)
  have hl : 113*(approx (k j)).1 ≤ 355*(approx (k j)).2 := by exact_mod_cast h₁.le
  simpa only [den,Nat.cast_sub hl,Nat.cast_mul,Nat.cast_ofNat] using he

theorem q_bounds (j : ℕ) :
    q j*stepUpper j ≤ (j:ℝ)+1/80 ∧ (j:ℝ)+1/80 < ((q j:ℝ)+1)*stepUpper j := by
  have hp : 0 < ((approx (k j)).2 : ℝ) := by exact_mod_cast denominator_pos _
  have hpos : 0 < stepUpper j := by linarith [delta_bounds.1,(step_bounds j).1]
  have hid : 0 < den j := by
    have h : 0 < (den j : ℝ) := by rw [den_eq]; positivity
    exact_mod_cast h
  have hl : (q j:ℝ)*(80*(den j:ℝ)) ≤ (80*(j:ℝ)+1)*(approx (k j)).2 := by
    exact_mod_cast (show q j*(80*den j) ≤ (80*j+1)*(approx (k j)).2 from
      Nat.div_mul_le_self _ _)
  have hu : (80*(j:ℝ)+1)*(approx (k j)).2 < ((q j:ℝ)+1)*(80*(den j:ℝ)) := by
    exact_mod_cast (show (80*j+1)*(approx (k j)).2 < (q j+1)*(80*den j) from
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _))
  rw [den_eq] at hl hu
  exact ⟨le_of_mul_le_mul_right (by linarith) hp,lt_of_mul_lt_mul_right (by linarith) hp.le⟩

theorem approx_error (j : ℕ) :
    j + (1:ℝ)/80 - 1/2000 < (q j:ℝ)*delta ∧ (q j:ℝ)*delta ≤ j + (1:ℝ)/80 := by
  obtain ⟨hl,hu⟩ := q_bounds j
  have hq := Nat.cast_nonneg (α := ℝ) (q j)
  have hj := Nat.cast_nonneg (α := ℝ) j
  have h₁ := mul_le_mul_of_nonneg_left (step_bounds j).1 hq
  have h₂ : (q j:ℝ) ≤ 50000*((j:ℝ)+1) := by
    linarith [mul_le_mul_of_nonneg_left delta_bounds.1.le hq]
  have he : ((q j:ℝ)+1)*(452/(4*(k j:ℝ)+1)) < 1/5000 := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have hs : 100000000000*((j : ℝ)+1) ≤ k j := by
      exact_mod_cast Nat.mul_le_mul_right (j+1) scale.property
    linarith
  have h₃ := mul_le_mul_of_nonneg_left (step_bounds j).2
    (show 0 ≤ (q j:ℝ)+1 by positivity)
  rw [mul_add] at h₃
  exact ⟨by linarith [delta_bounds.2],h₁.trans hl⟩

theorem q_increases : StrictMono q := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := (approx_error (j+1)).1
  push_cast at h
  have hp : 0 < delta := by linarith [delta_bounds.1]
  have hlt : (q j:ℝ)*delta < (q (j+1):ℝ)*delta := by linarith [(approx_error j).2]
  exact_mod_cast (lt_of_mul_lt_mul_right hlt hp.le)

theorem q_pos (j : ℕ) : 0 < q j := by
  by_contra! he
  have h := (approx_error j).1
  rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,zero_mul] at h
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem n_pos (j : ℕ) : 0 < n j := Nat.mul_pos (by decide) (q_pos j)

theorem n_increases : StrictMono n := fun _ _ h =>
  Nat.mul_lt_mul_of_pos_left (q_increases h) (by decide)

theorem b_pos (j : ℕ) : 0 < b j := by
  unfold b
  have hle : j ≤ q j := q_increases.id_le j
  have := q_pos j
  omega

theorem b_increases : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro j
  unfold b
  have hi : q j < q (j+1) := q_increases (Nat.lt_succ_self j)
  have hle : j ≤ q j := q_increases.id_le j
  omega

theorem height (j : ℕ) : |(b j:ℝ)-π*n j-1/80| < 1/2000 := by
  have hle : j ≤ 355*q j := by have hle : j ≤ q j := q_increases.id_le j; omega
  rw [b,Nat.cast_sub hle,n,abs_lt]
  push_cast
  have h := approx_error j
  unfold delta at h
  constructor <;> linarith

end Plane.Escape.Heights
