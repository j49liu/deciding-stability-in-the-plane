import Plane.ArmFinite
import Plane.ArmTransverseSign

/-!
# A test at an ordinary point of a curve of equilibria

The derivative order used in the test is constant along a short open
piece of the curve. The test never needs a formula for its tangent.
-/
noncomputable section
namespace Plane.Sector
open Filter Topology

variable {X : ℂ → ℂ} {γ : ℝ → ℂ} {v z : ℂ} {s : ℝ} {n m : ℕ}

private theorem tangent_unit {U : ℂ → ℂ} {u : ℂ → ℝ} {k : ℕ}
    (hh : ∀ᶠ y in 𝓝 z, X y = u y ^ k • U y)
    (hc : AnalyticAt ℝ U z) (he : diff X v k z = (k.factorial:ℝ) • U z)
    (hne : diff X v k z ≠ 0) (hx : X z = 0) (hz : z ∈ closure (Outward X)) :
    Along X z ↔ Tangent X (diff X v k) z := by
  have hf : (k.factorial:ℝ) ≠ 0 := by positivity
  have hu : U z ≠ 0 := fun h => hne (by rw [he,h,smul_zero])
  have hi : Tangent X (diff X v k) z ↔ Tangent X U z := by
    unfold Tangent
    simp only [he,map_smul,smul_eq_mul,mul_eq_zero,hf,false_or]
  rw [hi]
  constructor
  · intro h
    have hA : Active X z := ⟨hx,h,hz⟩
    exact hA.tangent hc.continuousAt (c := fun y => u y ^ k) hh
  exact fun h => h.along hc.continuousAt hu (c := fun y => u y ^ k) hh

theorem point_test (hx : AnalyticAt ℝ X (γ s)) (hg : AnalyticAt ℝ γ s)
    (hv : deriv γ s ≠ 0) (hz : ∀ᶠ t in 𝓝 s, X (γ t) = 0)
    (hf : ∀ᶠ t in 𝓝 s, First X v n (γ t))
    (he : ∀ᶠ y in 𝓝 (γ s), X y = 0 → diff X v n y = 0)
    (hr : ∀ B : ℂ → ℂ, Tangent X B (γ s) → B (γ s) ≠ 0 → inner ℝ (γ s) (B (γ s)) ≠ 0) :
    Active X (γ s) ↔ RadialTest X v n (γ s) := by
  have hn := hf.self_of_nhds.2
  have hl : ∀ᶠ t in 𝓝 s, ∀ j < n+1, diff X v j (γ t) = 0 :=
    hf.mono fun _ hh _ hj => hh.1 _ (Nat.le_of_lt_succ hj)
  have hs := along_deriv (diff_analytic hx v n) hg (hf.mono fun _ hh => hh.1 _ le_rfl)
  have hne := normal_ne hv hs ((diff_succ hx v n).symm.trans_ne hn)
  obtain ⟨u,U,_,hu,hh,hd,_⟩ := transverse_factor hg hx hne hl
  have ht := tangent_matrix hx hg hv hz he hn
  constructor
  · rintro ⟨hz',ha,hc⟩
    have h := (tangent_unit hh hu hd hn hz' hc).mp ha
    exact ⟨ht.mp h,(transverse_outward hg hx hne hl (hr _ h hn)).mp hc⟩
  rintro ⟨h₁,h₂⟩
  have h := ht.mpr h₁
  have hc := (transverse_outward hg hx hne hl (hr _ h hn)).mpr h₂
  exact ⟨hz.self_of_nhds,(tangent_unit hh hu hd hn hz.self_of_nhds hc).mpr h,hc⟩

end Plane.Sector
