import Plane.PadFlow
import Plane.SeriesOracleUniversal

/-! # Absolute Taylor tails in the product

The full multi-index includes every exponent of the new variables.
A term containing one of those variables vanishes, except for the
added diagonal linear terms.
-/
noncomputable section
namespace Plane.Pad.Power
open Euler.Net Finset

abbrev Multi (n : ℕ) := (ℕ × ℕ) × (Fin n → ℕ)

variable {n : ℕ}

def degree (k : Multi n) := k.1.1 + k.1.2 + ∑ i, k.2 i

def monomial (x : Pt × Extra n) (k : Multi n) :=
  (x.1 0 ^ k.1.1 * x.1 1 ^ k.1.2) * ∏ i, x.2 i ^ k.2 i

def unit (j : Fin n) : Multi n := ((0,0),Pi.single j 1)

theorem unit_degree (j : Fin n) : degree (unit j) = 1 := by
  simp [degree,unit,Pi.single_apply]

theorem unit_monomial (x : Pt × Extra n) (j : Fin n) : monomial x (unit j) = x.2 j := by
  simp [monomial,unit,Pi.single_apply]

def coefficients (A : ℕ × ℕ → Pt) (k : Multi n) : Pt × Extra n :=
  (if k.2 = 0 then A k.1 else 0, fun i => if k = unit i then -10 else 0)

def AbsoluteTail (A : Multi n → Pt × Extra n) (R d N : ℕ) :=
  ∀ s : Finset (Multi n), (∀ k ∈ s, N ≤ degree k) →
    ∑ k ∈ s, (R:ℝ)^degree k * ‖A k‖ ≤ (1:ℝ)/2^d

variable {p : Series.Taylor} {A : ℕ × ℕ → Pt} {e R d N : ℕ} {F : Pt → Pt}

theorem expand (n : ℕ) (h : Series.ExactName p e A F) (x : Pt × Extra n) :
    HasSum (fun k => monomial x k • coefficients A k) (field n F x) := by
  let f := fun k : Multi n => monomial x k • coefficients A k
  have h₁ : HasSum (fun k => (f k).1) (F x.1) := by
    let g := fun a : ℕ × ℕ => (a,(0:Fin n → ℕ))
    have hg : Function.Injective g := fun _ _ he => congrArg Prod.fst he
    apply (hg.hasSum_iff _).mp
    · simpa [f,coefficients,monomial,g,Function.comp_def] using h.represents x.1
    intro k hk
    have hw : k.2 ≠ 0 := fun h => hk ⟨k.1,Prod.ext rfl h.symm⟩
    simp [f,coefficients,hw]
  have h₂ : HasSum (fun k => (f k).2) ((-10:ℝ) • x.2) := by
    apply Pi.hasSum.mpr
    intro i
    have ht : (f (unit i)).2 i = ((-10:ℝ) • x.2) i := by
      simp [f,unit_monomial,coefficients,mul_comm]
    rw [← ht]
    exact hasSum_single (f := fun k => (f k).2 i) (unit i) (by
      intro k hk; simp [f,coefficients,hk])
  exact h₁.prodMk h₂

theorem tail (n : ℕ) (h : Series.AbsoluteTail A R d N) :
    AbsoluteTail (coefficients (n := n) A) R d (N+2) := by
  intro s hs
  let t := s.filter (fun k => k.2 = 0)
  have ht : ∀ a ∈ t.image Prod.fst, N ≤ a.1 + a.2 := by
    intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    obtain ⟨hk,hw⟩ := mem_filter.mp hk
    have hh := hs k hk
    simp [degree,hw] at hh
    omega
  have hi : Set.InjOn Prod.fst (t : Set (Multi n)) := by
    intro a ha b hb he
    exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have he (k : Multi n) (hk : k ∈ s) : (coefficients A k).2 = 0 := by
    funext i
    have hne : k ≠ unit i := by
      intro hh
      have := hs k hk
      rw [hh,unit_degree] at this
      omega
    simp [coefficients,hne]
  have hb := h _ ht
  rw [sum_image hi] at hb
  apply le_trans _ hb
  unfold t
  rw [sum_filter]
  apply sum_le_sum
  intro k hk
  rw [Prod.norm_def,he k hk,norm_zero,max_eq_left (norm_nonneg _)]
  by_cases hw : k.2 = 0 <;> simp [coefficients,degree,hw]

end Plane.Pad.Power
