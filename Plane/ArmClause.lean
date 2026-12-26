import Plane.BranchQueryDefs
import Plane.ArmPad
import Plane.ArmJetTest

/-! # Compiling the bounded jet test into a disjunction of sign conditions -/
noncomputable section
namespace Plane.Chain.Arm
open Plane.Sector
open Escape (coords)

abbrev Pair := Fin 2 → Poly
abbrev Clause := List (Poly × Bool)

def equality (p : Pair) : Clause := [(p 0,false),(p 1,false)]
def magnitude (p : Pair) := times (p 0) (p 0) ++ times (p 1) (p 1)
def radial (p : Pair) := times [[0]] (p 0) ++ times [[1]] (p 1)

def clause (J A : ℕ → Pair) (n : ℕ) : Clause :=
  (List.range (n+1)).flatMap (fun j => equality (J j)) ++
    equality (A n) ++ [(magnitude (J (n+1)),true)] ++
    (if (n+1) % 2 = 1 then [] else [(radial (J (n+1)),true)])

def query (J A : ℕ → Pair) (m : ℕ) : Query :=
  (List.range m).map (clause J A)

def All (w : ℕ → ℝ) (C : Clause) :=
  ∀ p ∈ C, if p.2 then 0 < value w p.1 else value w p.1 = 0

variable {w : ℕ → ℝ} {z : ℂ} {p : Pair}

lemma append (w : ℕ → ℝ) (C D : Clause) : All w (C ++ D) ↔ All w C ∧ All w D := by
  simp only [All,List.mem_append,or_imp,forall_and]

lemma singleton (w : ℕ → ℝ) (p : Poly) : All w [(p,true)] ↔ 0 < value w p := by
  simp [All]

lemma eq_iff (h : ∀ k, value w (p k) = coords z k) :
    All w (equality p) ↔ z = 0 := by
  rw [← coords.map_eq_zero_iff]
  simp only [All,equality,List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,
    forall_eq, Bool.false_eq_true,ite_false,h]
  exact ⟨fun h => by ext k; fin_cases k; exact h.1; exact h.2,fun h => by rw [h]; exact ⟨rfl,rfl⟩⟩

lemma mag_iff (h : ∀ k, value w (p k) = coords z k) :
    0 < value w (magnitude p) ↔ z ≠ 0 := by
  rw [magnitude,value_append,times_value,times_value,h,h,Ne,← coords.map_eq_zero_iff]
  constructor
  · intro hp hz
    rw [hz] at hp
    simp at hp
  intro hn
  by_contra! h
  have h₀ : coords z 0 = 0 := by nlinarith [sq_nonneg (coords z 1)]
  have h₁ : coords z 1 = 0 := by nlinarith [sq_nonneg (coords z 0)]
  apply hn
  ext k
  fin_cases k
  · exact h₀
  exact h₁

lemma radial_eq {x : ℂ} (hx : w 0 = x.re) (hy : w 1 = x.im)
    (h : ∀ k, value w (p k) = coords z k) :
    value w (radial p) = inner ℝ x z := by
  rw [radial,value_append,times_value,times_value,h,h]
  change value w [[0]] * z.re + value w [[1]] * z.im = _
  simp [word,value,hx,hy,Complex.inner]
  ring


lemma flat (w : ℕ → ℝ) (J : ℕ → Pair) (n : ℕ) :
    All w ((List.range (n+1)).flatMap (fun j => equality (J j))) ↔
      ∀ j ≤ n, All w (equality (J j)) := by
  constructor
  · intro h j hj p hp
    exact h p (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),hp⟩)
  · intro h p hp
    obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp hp
    exact h j (Nat.le_of_lt_succ (List.mem_range.mp hj)) p hp

lemma parity (w : ℕ → ℝ) (n : ℕ) (p : Poly) :
    All w (if (n+1) % 2 = 1 then [] else [(p,true)]) ↔ Odd (n+1) ∨ 0 < value w p := by
  rw [Nat.odd_iff]
  split <;> simp_all [All]

theorem clause_iff {x v : ℂ} {X : ℂ → ℂ} {J A : ℕ → Pair} {n : ℕ}
    (hx : w 0 = x.re) (hy : w 1 = x.im)
    (hj : ∀ j ≤ n+1, ∀ k, value w (J j k) = coords (Sector.diff X v j x) k)
    (ha : ∀ k, value w (A n k) =
      coords (fderiv ℝ (Sector.diff X v n) x (Sector.diff X v (n+1) x)) k) :
    All w (clause J A n) ↔ First X v n x ∧ RadialTest X v n x := by
  have hl : (∀ j ≤ n, All w (equality (J j))) ↔ ∀ j ≤ n, Sector.diff X v j x = 0 :=
    forall_congr' fun j => forall_congr' fun h =>
      eq_iff (hj j (Nat.le_succ_of_le h))
  rw [clause,append,append,append,parity,singleton,flat,hl,eq_iff ha,
    mag_iff (hj _ le_rfl),radial_eq hx hy (hj _ le_rfl),First,RadialTest]
  tauto

end Plane.Chain.Arm
