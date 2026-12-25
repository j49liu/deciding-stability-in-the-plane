import Plane.Score

/-!
# A nonnegative event label and a penalty with exact zeros

The label coordinate is πj at the lattice point for event j, and the
distinguished coordinate is π. Their product after adding the latter to
the former is π²(j+1). Squaring all raw coordinates makes this polynomial
nonnegative everywhere. A separate coordinate q allows the interval test
for π to vanish exactly.
-/

noncomputable section
namespace Plane.Return.Focus.Lattice
open Scalar Scalar.Penalty Real Plane.Score

abbrev Inputs (m : ℕ) := Option (Coordinates m)
variable {m : ℕ}

def raw (X : Inputs m → ℝ) : Coordinates m → ℝ
  | none => X (some none)^2
  | some i => X (some (some i))

def point (X : Inputs m → ℝ) := lift (raw X)

theorem point_eq (X : Inputs m → ℝ) (i : Coordinates m) :
    point X i = X (some i)^2 := by cases i <;> rfl

def label (Y : Coordinates m → ℝ) := Y none * (Y none + Y (some none))

def marker (X : Inputs m → ℝ) := label (point X)

def guard (X : Inputs m → ℝ) := 1 - 4*(point X none-3)^2 - X none^2

def penalty (K d : ℕ) (F : ℕ → (Coordinates m → ℝ) → ℝ)
    (e : ℕ) (X : Inputs m → ℝ) :=
  let B := weight K d e (point X)
  guard X ^ 2 + (B * F e (point X)) ^ 2 + ∑ i, (B * sin (point X i)) ^ 2

variable {K d : ℕ} {F : ℕ → (Coordinates m → ℝ) → ℝ} {e : ℕ}
  {X : Inputs m → ℝ}

theorem marker_nonneg (X : Inputs m → ℝ) : 0 ≤ marker X := by
  simp only [marker,label,point_eq]
  positivity

theorem penalty_nonneg : 0 ≤ penalty K d F e X := by
  simp only [penalty]
  positivity

theorem label_lattice (k : Option (Fin m) → ℕ) :
    label (Penalty.lattice k) = π^2*((k none:ℝ)+1) := by
  simp only [label,Penalty.lattice]
  ring

def exactPoint (k : Option (Fin m) → ℕ) : Inputs m → ℝ
  | none => √(1-4*(π-3)^2)
  | some i => √(Penalty.lattice k i)

theorem point_exact (k : Option (Fin m) → ℕ) :
    point (exactPoint k) = Penalty.lattice k := by
  funext i
  rw [point_eq,exactPoint,sq_sqrt]
  cases i <;> simp only [Penalty.lattice] <;> positivity

theorem penalty_exact {k : Option (Fin m) → ℕ} (h : F e (Penalty.lattice k) = 0) :
    penalty K d F e (exactPoint k) = 0 := by
  have hp : 0 ≤ 1-4*(π-3)^2 := by nlinarith [pi_lt_d2,pi_gt_three]
  have hg : guard (exactPoint k) = 0 := by
    rw [guard,point_exact,Penalty.lattice,exactPoint,sq_sqrt hp,sub_self]
  simp [penalty,hg,point_exact,h,sin_lattice]

private theorem raise_degree {G : ℕ → (Coordinates m → ℝ) → ℝ} {C : ℝ} {b : ℕ}
    (hc : 0 < C) (hl : PolyLip G C b) (hd : b ≤ d) : PolyLip G C d := by
  intro e X Y
  refine (hl e X Y).trans ?_
  gcongr
  linarith [norm_nonneg X,norm_nonneg Y,Nat.cast_nonneg (α := ℝ) e]

theorem common_weight (hF : PolynomialSubst F) :
    ∃ (K d : ℕ) (C L : ℝ), 0 < C ∧ 0 < L ∧ 2*C+1 < (K:ℝ) ∧ 2*L+1 < (K:ℝ) ∧
      PolyLip F C d ∧ PolyLip (fun _ (Y : Coordinates m → ℝ) => 4*label Y) L d := by
  have hs : Sine (fun _ (Y : Coordinates m → ℝ) => 4*label Y) := by
    simpa [label] using (Sine.const 4).mul ((Sine.coord (none : Coordinates m)).mul
      ((Sine.coord none).add (Sine.coord (some none))))
  obtain ⟨C,hc,b,hb⟩ := hF.polyLip
  obtain ⟨L,hl,c,hd⟩ := hs.growth
  obtain ⟨K,hK⟩ := exists_nat_gt (max (2*C+1) (2*L+1))
  exact ⟨K,max b c,C,L,hc,hl,(max_lt_iff.mp hK).1,(max_lt_iff.mp hK).2,
    raise_degree hc hb (le_max_left ..),raise_degree hl hd (le_max_right ..)⟩

theorem round {C L : ℝ} (hc : 0 < C) (hl : 0 < L) (hK : 2*C+1 < (K:ℝ))
    (hK' : 2*L+1 < (K:ℝ)) (hf : PolyLip F C d)
    (hs : PolyLip (fun _ (Y : Coordinates m → ℝ) => 4*label Y) L d)
    (h : penalty K d F e X ≤ 1) :
    ∃ k, |F e (Penalty.lattice k)| < 1 ∧
      |marker X - π^2*((k none:ℝ)+1)| ≤ 1/4 := by
  let B := weight K d e (point X)
  have hb : 1 ≤ B := weight_lower (by linarith) _ _ _
  have hsum : 0 ≤ ∑ i, (B * sin (point X i))^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  change guard X^2 + (B * F e (point X))^2 + ∑ i, (B * sin (point X i))^2 ≤ 1 at h
  have ht : (B * F e (point X))^2 ≤ 1 := by linarith [sq_nonneg (guard X)]
  have hg : guard X^2 ≤ 1 := by linarith [sq_nonneg (B * F e (point X))]
  have hx : (raw X none - 3)^2 ≤ 1 := by
    change (point X none - 3)^2 ≤ 1
    have hu : -1 ≤ guard X := by nlinarith [sq_nonneg (guard X + 1)]
    unfold guard at hu
    linarith [sq_nonneg (X none)]
  have hi (i : Coordinates m) : (B * sin (point X i))^2 ≤ 1 := by
    have hu : (B * sin (point X i))^2 ≤ ∑ j, (B * sin (point X j))^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (B * sin (point X j))) (Finset.mem_univ _)
    linarith [sq_nonneg (guard X),sq_nonneg (B * F e (point X))]
  obtain ⟨k,hk⟩ := near_lattice (raw X) (zero_lt_one.trans_le hb) hx hi
  refine ⟨k,small_at_lattice hc hf hK ht hk,?_⟩
  let G (Y : Coordinates m → ℝ) := 4*label Y - 4*marker X
  have hG : PolyLip (fun _ => G) L d := by
    intro e Y Z
    simpa only [G,sub_sub_sub_cancel_right] using hs e Y Z
  have h₀ : (B * G (point X))^2 ≤ 1 := by simp [G,marker]
  have hh := small_at_lattice hl hG hK' (e := e) (X := point X) h₀ hk
  unfold G at hh
  rw [label_lattice,abs_lt] at hh
  rw [abs_le]
  constructor <;> linarith [hh.1,hh.2]

end Plane.Return.Focus.Lattice
