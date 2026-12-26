import Plane.TaylorArmTerms
import Mathlib.Data.List.Forall2

/-! # Encoding one alternative of the finite jet criterion -/
noncomputable section
namespace Plane.Foliate.TaylorArm
open Euler.Net Filter Topology AlgebraicSeries
open Escape (coords)
open TaylorAlg (Named)
open TaylorSign (Query Represents)

variable {A : Resolve.Jet} {e : ℕ} {X : ℂ → ℂ}
  {u v : Query} {P Q : Pt → Prop}

theorem congr (h : Represents u P) (he : ∀ z, P z ↔ Q z) : Represents u Q :=
  (funext fun z => propext (he z) : P = Q) ▸ h

theorem append (hu : Represents u P) (hv : Represents v Q) :
    Represents (u ++ v) (fun z => P z ∧ Q z) := by
  obtain ⟨L,hl,hp⟩ := hu
  obtain ⟨K,hk,hq⟩ := hv
  refine ⟨L++K,List.rel_append hl hk,?_⟩
  filter_upwards [hp,hq] with z hz ht
  simp only [hz,ht,List.mem_append,or_imp,forall_and]

theorem empty : Represents [] (fun _ => True) :=
  ⟨[],.nil,Eventually.of_forall fun _ => by simp⟩

theorem positive {f : Pt → ℝ} (h : Named e f) :
    Represents [(e,true)] (fun z => 0 < f z) :=
  ⟨[(f,true)],.cons ⟨h,rfl⟩ .nil,Eventually.of_forall fun _ => by simp⟩

theorem zero_rep {c : Fin 2 → ℕ} (h : ∀ i, Named (c i) (comp X i)) :
    Represents (zero c) (fun z => X (coords.symm z) = 0) := by
  refine ⟨[(comp X 0,false),(comp X 1,false)],.cons ⟨h 0,rfl⟩
    (.cons ⟨h 1,rfl⟩ .nil),Eventually.of_forall fun z => ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Bool.false_eq_true,ite_false,comp,pointField]
  rw [← coords.map_eq_zero_iff]
  exact ⟨fun hz => by rw [hz]; exact ⟨rfl,rfl⟩,fun hz => by
    funext i; fin_cases i; exact hz.1; exact hz.2⟩

theorem flat {f : ℕ → Query} {R : ℕ → Pt → Prop} (h : ∀ j, Represents (f j) (R j))
    (n : ℕ) : Represents ((List.range n).flatMap f) (fun z => ∀ j < n, R j z) := by
  induction n with
  | zero => simpa using empty
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact congr (append ih (h n)) fun _ => Nat.forall_lt_succ_right.symm


def Condition (X : ℂ → ℂ) (s n : ℕ) (z : Pt) :=
  Sector.First X (Chain.slope s) n (coords.symm z) ∧
    Sector.RadialTest X (Chain.slope s) n (coords.symm z)

theorem clause_correct (he : Coefficients BlowupJet.machine e A)
    (hf : Resolve.Expansion A (pointField X)) (ha : AnalyticAt ℝ X 0) (s n : ℕ) :
    Represents (clause e s n) (Condition X s n) := by
  let D := Sector.diff X (Chain.slope s)
  have hj := jet_correct he hf ha s
  have h₀ := flat (f := fun j => zero (jet e s j)) (R := fun j z => D j (coords.symm z) = 0)
    (fun j => zero_rep (hj j)) (n+1)
  have h₁ := zero_rep (matrix_correct he hf ha s n)
  have h₂ := positive (mag_correct (hj (n+1)))
  have h₃ : Represents (if (n+1)%2 = 1 then [] else [(radial (jet e s (n+1)),true)])
      (fun z => Odd (n+1) ∨ 0 < inner ℝ (coords.symm z) (D (n+1) (coords.symm z))) := by
    split
    · rename_i ht
      exact congr empty (by simp [Nat.odd_iff,ht])
    rename_i ht
    exact congr (positive (radial_correct (hj (n+1)))) (by simp [Nat.odd_iff,ht,D])
  apply congr (append (append (append h₀ h₁) h₂) h₃)
  intro z
  simp only [Condition,Sector.First,Sector.RadialTest,Complex.normSq_pos,
    Nat.lt_succ_iff,D]
  tauto

end Plane.Foliate.TaylorArm
