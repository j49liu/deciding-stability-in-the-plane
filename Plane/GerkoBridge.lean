import Plane.GerkoOrbitImage

/-!
# Transferring the degree bound to isolated cycles in the scaled chart

The only finiteness input is the explicit proposition Hilbert16.ODE.Uniform.
The map between the counted objects is an injection on orbit sets. It forgets
both the parametrization and the choice of a periodic starting point.
-/

open Set Hilbert16.ODE

namespace Plane.Evolution.PolynomialChart

variable (d : ℕ) (C : ℕ → ℕ → ℂ)

local notation "L" => Complex.equivRealProdCLM
local notation "P" => componentPoly d (fun j i => Complex.re (C j i))
local notation "Q" => componentPoly d (fun j i => Complex.im (C j i))

theorem gerko_isolated {x : ℂ} (hx : (forward d C).IsolatedCycle x)
    (hn : raw d C x ≠ 0) :
    LimitCycle P Q (L '' (forward d C).Cycle x) := by
  obtain ⟨hr,he⟩ := retiming d C
  have hrx := (he x).mpr hx.1.2
  obtain ⟨U,ho,hu,hi⟩ := hx.neighborhood (complete_forward d C) (reverse d C)
  refine ⟨?_,L '' U,(L).isOpenMap _ ho,image_mono hu,?_⟩
  · rw [← hr.cycle hrx hx.1.2]
    exact gerko_orbit d C hrx hn
  · intro S hs hsub
    obtain ⟨y,hy,_,rfl⟩ := gerko_original d C hs
    have hy' := (he y).mp hy.2
    rw [hr.cycle hy.2 hy'] at hsub ⊢
    have hyU : y ∈ U := by
      have hym : y ∈ (forward d C).Cycle y := ⟨0,mem_Ici.mpr le_rfl,(forward d C).start y⟩
      obtain ⟨z,hz,he'⟩ := hsub (mem_image_of_mem L hym)
      exact (L).injective he' ▸ hz
    rw [hi y ⟨hy.1,hy'⟩ hyU]

/-- At any degree the count of regular isolated cycles is bounded by
the count for the two unscaled coordinate polynomials. -/
theorem isolated_encard :
    ((forward d C).Cycle '' {x | (forward d C).IsolatedCycle x ∧ raw d C x ≠ 0}).encard ≤
      {S | LimitCycle P Q S}.encard := by
  refine encard_le_encard_of_injOn (f := Set.image L) ?_ (Set.image_injective.mpr
    (L).injective).injOn
  rintro _ ⟨x,⟨hx,hn⟩,rfl⟩
  exact gerko_isolated d C hx hn

theorem isolated_bound (h : Uniform) (d : ℕ) :
    ∃ B : ℕ, ∀ C : ℕ → ℕ → ℂ, Unique d C →
      ((forward d C).Cycle '' {x | (forward d C).IsolatedCycle x}).encard ≤ B := by
  obtain ⟨B,hB⟩ := raw_cycle_bound h d
  refine ⟨B,fun C hz => ?_⟩
  apply le_trans _ ((isolated_encard d C).trans (hB C))
  apply encard_le_encard
  apply image_mono
  exact fun x hx => ⟨hx,hz x hx.1.1⟩

theorem isolated_finite (h : Uniform) (d : ℕ) (C : ℕ → ℕ → ℂ) (hz : Unique d C) :
    ((forward d C).Cycle '' {x | (forward d C).IsolatedCycle x}).Finite := by
  obtain ⟨_,hB⟩ := isolated_bound h d
  exact finite_of_encard_le_coe (hB C hz)

end Plane.Evolution.PolynomialChart
