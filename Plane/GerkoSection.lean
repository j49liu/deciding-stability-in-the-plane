import Plane.GerkoOrbitImage
import Plane.ReturnHilbert

/-!
# Counting polynomial return points without counting equilibria

A fixed point on a first-return interval cannot be a stationary point.
Thus we do not need to impose uniqueness of equilibria anywhere in the plane.
-/
noncomputable section

namespace Plane.Return
open Set Filter Topology Evolution Evolution.PolynomialChart LocalFlow

theorem orbit_cycle {f : Evolution ℂ} {x : ℂ} (hp : f.Returns x) :
    orbit f x = f.Cycle x := by
  ext y
  exact ⟨fun ⟨t,ht,_,he⟩ => ⟨t,ht,he⟩,fun ⟨t,ht,he⟩ => ⟨t,ht,hp.live t ht,he⟩⟩

def realCycles (d : ℕ) (C : ℕ → ℕ → ℂ) : Set (Set (ℝ × ℝ)) :=
  {S | Hilbert16.ODE.LimitCycle (componentPoly d fun j i => (C j i).re)
    (componentPoly d fun j i => (C j i).im) S}

variable {d : ℕ} {C : ℕ → ℕ → ℂ} {P : ℝ → ℝ} {a r : ℝ}

theorem Section.regular_point (S : Section (original d C) P a)
    (h : S.First) (hr : r ∈ Ioo 0 a) : raw d C (S.ray r) ≠ 0 := by
  intro hz
  have ht := S.time_pos hr
  have hc : Arc (raw d C) (S.ray r) (S.time r/2) (fun _ => S.ray r) :=
    ⟨rfl,fun t _ => by rw [hz]; exact hasDerivAt_const t _⟩
  exact h _ hr _ ⟨half_pos ht,half_lt_self ht⟩ _ hr.1
    (hc.value (raw_regular d C).locallyLipschitz)

local notation "L" => Complex.equivRealProdCLM

theorem gerko_limit {x : ℂ} (hp : (original d C).Returns x)
    (hn : raw d C x ≠ 0) (hc : orbit (original d C) x ∈ LimitCycles (original d C)) :
    L '' orbit (original d C) x ∈ realCycles d C := by
  obtain ⟨_,V,hV,hsub,honly⟩ := hc
  refine ⟨by rw [orbit_cycle hp]; exact gerko_orbit d C hp hn,
    L '' V,(L).isOpenMap _ hV,image_mono hsub,?_⟩
  intro U hu hu'
  obtain ⟨y,hy,_,rfl⟩ := gerko_original d C hu
  rw [← orbit_cycle hy.2] at hu' ⊢
  exact congrArg (fun A => L '' A) (honly _ ⟨y,hy.1,hy.2,rfl⟩
    ((image_subset_image_iff (L).injective).mp hu'))

namespace Predictor

theorem AnalyticSection.polynomial_count (s : AnalyticSection (original d C) P a)
    {B : ℕ} (hb : (realCycles d C).encard ≤ B) :
    (∀ r ∈ Ioo 0 a, P r = r) ∨ ((Fixed P a).Finite ∧ (Fixed P a).ncard ≤ B) := by
  by_cases hc : ∀ r ∈ Ioo 0 a, P r = r
  · exact .inl hc
  let k := fun r => L '' orbit (original d C) (s.ray r)
  have hmap : MapsTo k (Fixed P a) (realCycles d C) := by
    intro r hr
    apply gerko_limit (s.toSection.periodic_of_fixed hr)
      (s.toSection.regular_point s.no_earlier hr.1)
    apply s.toSection.limit_cycle s.no_earlier
      (s.toSection.tubes_of_projection s.no_earlier s.projection s.ray_cont s.through_zero) hr
    rcases (s.analytic r hr.1).eventually_eq_or_eventually_ne analyticAt_id with he|he
    · have hh := s.analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
        isPreconnected_Ioo hr.1 he
      exact (hc fun _ hy => hh hy).elim
    exact he
  have hinj : InjOn k (Fixed P a) := fun _ hr _ hr' he =>
    s.toSection.cycle_injective s.no_earlier hr hr' (Set.image_injective.mpr (L).injective he)
  have hf := finite_of_encard_le_coe hb
  refine .inr ⟨Finite.of_injOn hmap hinj hf,(ncard_le_ncard_of_injOn _ hmap hinj hf).trans ?_⟩
  rwa [← Nat.cast_le (α := ℕ∞),hf.cast_ncard_eq]

end Predictor
end Plane.Return
