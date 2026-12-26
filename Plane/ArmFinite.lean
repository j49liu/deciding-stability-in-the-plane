import Plane.ArmRank

/-! # A finite bound for the normal orders on all arms -/
noncomputable section
namespace Plane.Sector
open Filter Topology

def First (X : ℂ → ℂ) (v : ℂ) (n : ℕ) (z : ℂ) :=
  (∀ j ≤ n, diff X v j z = 0) ∧ diff X v (n+1) z ≠ 0

def RadialTest (X : ℂ → ℂ) (v : ℂ) (n : ℕ) (z : ℂ) :=
  fderiv ℝ (diff X v n) z (diff X v (n+1) z) = 0 ∧
    (Odd (n+1) ∨ 0 < inner ℝ z (diff X v (n+1) z))

def JetTest (X : ℂ → ℂ) (v : ℂ) (m : ℕ) (z : ℂ) :=
  ∃ n < m, First X v n z ∧ RadialTest X v n z

variable {X : ℂ → ℂ} {γ : ℝ → ℂ} {v z : ℂ} {s : ℝ} {n m : ℕ}

theorem First.unique (h : First X v n z) (h' : First X v m z) : n = m := by
  rcases lt_trichotomy n m with hl|he|hg
  · exact (h.2 (h'.1 _ hl)).elim
  · exact he
  exact (h'.2 (h.1 _ hg)).elim

theorem First.test (h : First X v n z) (hl : n < m) :
    JetTest X v m z ↔ RadialTest X v n z := by
  refine ⟨?_,fun hh => ⟨n,hl,h,hh⟩⟩
  rintro ⟨k,_,hk,ht⟩
  rwa [h.unique hk]

theorem first_along (ha : AnalyticAt ℝ X 0) (hg : AnalyticAt ℝ γ 0) (hz : γ 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), X (γ t) = 0) (hm : diff X v m 0 ≠ 0) :
    ∃ n < m, ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → First X v n (γ t) := by
  classical
  let P (j : ℕ) := ¬ ∀ᶠ t in 𝓝 (0:ℝ), diff X v j (γ t) = 0
  have hp : P m := fun h => hm (by simpa only [hz] using h.self_of_nhds)
  have ex : ∃ j, P j := ⟨m,hp⟩
  have hl := Nat.find_min' ex hp
  have hh := Nat.find_spec ex
  have h₀ : ¬P 0 := fun h => h (he.mono fun _ h => (diff_zero ..).trans h)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    intro h; apply h₀; rwa [← h])
  rw [hn] at hh hl
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j ≤ n, diff X v j (γ t) = 0 := by
    apply (eventually_all_finite (Set.finite_Iic n)).mpr
    intro j hj
    exact not_not.mp (Nat.find_min ex (by rw [hn]; exact Nat.lt_succ_of_le hj))
  have hc : AnalyticAt ℝ (diff X v (n+1) ∘ γ) 0 := (diff_analytic ha _ _).comp_of_eq hg hz
  rcases hc.eventually_eq_or_eventually_ne (analyticAt_const (v := (0:ℂ))) with h|h
  · exact (hh h).elim
  refine ⟨n,hl,?_⟩
  filter_upwards [hu,eventually_nhdsWithin_iff.mp h] with t hu' hv ht using ⟨hu',hv ht⟩

end Plane.Sector
