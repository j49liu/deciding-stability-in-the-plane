import Plane.NetUpper
import Rates.Oracle

/-! # Turning strict comparisons into numerical distance oracles -/
noncomputable section
namespace Plane.Distance
open Euler.Net Scalar Rates Classical

def halt (_ : Unit) := bit Machine.Predicate

/-- The output is the numerator of a rational with denominator p+1. -/
def Approximates (f : Pt → ℝ) (c : ℕ) : Prop :=
  ∃ n : ℕ × ℕ → ℕ, Algorithm halt (fun _ => n) ∧ ∀ i p : ℕ,
    |(n (i,p):ℝ)/(p+1) - f (pt i)| ≤ (c:ℝ)/(p+1)

abbrev Test := ℕ × ℕ × ℕ

theorem test {P : Test → Prop} (hp : REPred P) :
    Algorithm halt (fun _ (z : Test) => decide (P z)) := by
  obtain ⟨a,ha,h⟩ := bounded_matrix hp
  have he : PrimrecPred (fun x : ℕ => x = 1) := Primrec.eq.comp .id (.const 1)
  apply (((Algorithm.query (O := halt)).comp (Algorithm.pr ha)).map he.decide).of_eq
  intro _ z
  simp [halt,bit_one,h]

theorem approximate {f : Pt → ℝ} {P : Test → Prop}
    (ha : Algorithm halt (fun _ (z : Test) => decide (P z)))
    (h₀ : ∀ x, 0 ≤ f x)
    (hs : ∀ i n p : ℕ, (f (pt i) < (n:ℝ)/(p+1) → P (i,n,p)) ∧
      (P (i,n,p) → f (pt i) ≤ (n:ℝ)/(p+1))) : Approximates f 1 := by
  have hx (z : ℕ × ℕ) : ∃ n, P (z.1,n,z.2) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (f (pt z.1)*(z.2+1))
    exact ⟨n,(hs _ _ _).1 ((lt_div_iff₀ (by positivity)).mpr hn)⟩
  let k z := Nat.find (hx z)
  have hg : Algorithm halt (fun _ => k) := by
    have hu := ha.comp (Algorithm.pr (show Primrec (fun z : (ℕ × ℕ) × ℕ =>
      (z.1.1,z.2,z.1.2)) from (Primrec.fst.comp .fst).pair (.pair .snd (Primrec.snd.comp .fst))))
    exact hu.least (fun _ x => ⟨decide_eq_true (Nat.find_spec (hx x)),
      fun _ hn => decide_eq_false (Nat.find_min (hx x) hn)⟩)
  refine ⟨k,hg,fun i p => ?_⟩
  have h₁ := (hs i (k (i,p)) p).2 (Nat.find_spec (hx (i,p)))
  rw [abs_of_nonneg (sub_nonneg.mpr h₁),Nat.cast_one]
  by_cases hk : k (i,p) = 0
  · rw [hk,Nat.cast_zero,zero_div]
    exact (sub_nonpos.mpr (h₀ (pt i))).trans (by positivity)
  have h₂ : ¬ P (i,k (i,p)-1,p) :=
    Nat.find_min (hx (i,p)) (show k (i,p)-1 < k (i,p) by omega)
  have h₃ := le_of_not_gt (mt (hs _ _ _).1 h₂)
  rw [Nat.cast_sub (by omega),Nat.cast_one,sub_div] at h₃
  linarith

theorem upper {f : Pt → ℝ} (h₀ : ∀ x, 0 ≤ f x)
    (h : REPred (fun z : Test => f (pt z.1) < (z.2.1:ℝ)/(z.2.2+1))) :
    Approximates f 1 :=
  approximate (test h) h₀ (fun _ _ _ => ⟨id,LT.lt.le⟩)

theorem lower {f : Pt → ℝ} (h₀ : ∀ x, 0 ≤ f x)
    (h : REPred (fun z : Test => (z.2.1:ℝ)/(z.2.2+1) < f (pt z.1))) :
    Approximates f 1 := by
  apply approximate (P := fun z => f (pt z.1) ≤ (z.2.1:ℝ)/(z.2.2+1)) _ h₀
    (fun _ _ _ => ⟨LT.lt.le,id⟩)
  apply ((test h).map Primrec.not).of_eq
  intro _ z
  by_cases hz : (z.2.1:ℝ)/(z.2.2+1) < f (pt z.1)
  · simp [hz,not_le.mpr hz]
  · simp [hz,not_lt.mp hz]

end Plane.Distance
