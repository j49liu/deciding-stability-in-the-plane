import Plane.Circle

/-! # One uniform family with at most one periodic circle -/
namespace Plane.Interpolation
open Plane.ODE Plane.Radial Scalar Rates Universal Plane.Index

structure Instance where
  labels : ℕ → ℕ → Prop
  w : Schedule labels
  total : ∀ e, Total e ↔ ∀ n, labels e n
  unique : ∀ e, Set.Subsingleton {n | ¬ labels e n}

theorem exists_instance : Nonempty Instance := by
  obtain ⟨R,hR,he,hu⟩ := omit_one enumerable
  exact ⟨R,Classical.choice (schedule hR),he,hu⟩

namespace Instance
noncomputable section
variable (p : Instance) (e : ℕ)

def F := vector p.w e

theorem equilibrium (z : ℂ) : p.F e z = 0 ↔ z = 0 := sole _ _

theorem forward (z : ℂ) : ∃ X, Solves (p.F e) z X := exists_forward p.w e z

theorem small {z : ℂ} (hz : ‖z‖ ≤ 1/2) : Basin (p.F e) z :=
  basin p.w e (by linarith)

theorem circle {z y : ℂ} (hz : z ≠ 0) (hy : y ≠ 0)
    (ha : returns p.w e z) (hb : returns p.w e y) : ‖z‖ = ‖y‖ := by
  obtain ⟨n,hn,ha⟩ := (return_iff p.w e hz).mp ha
  obtain ⟨m,hm,hb⟩ := (return_iff p.w e hy).mp hb
  have he : n = m := p.unique e ha hb
  subst m
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp (hn.trans hm.symm)

theorem periodic {z : ℂ} (hz : z ≠ 0) (ha : returns p.w e z) :
    Solves (p.F e) z (fun t => z * Complex.exp (t * Complex.I)) :=
  rotates p.w e ((zeros p.w e (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))).mpr
    ((return_iff p.w e hz).mp ha))

theorem not_gas_iff : ¬GAS (p.F e) ↔ ∃ z : ℂ, z ≠ 0 ∧ returns p.w e z := by
  rw [F,vector,gas_iff]
  constructor
  · intro h
    obtain ⟨n,hn⟩ := not_forall.mp h
    let x : ℝ := 2*(n:ℝ)+1
    have hx : 0 < x := by unfold x; positivity
    have hz : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
    refine ⟨_,hz,(return_iff _ _ hz).mpr ⟨n,?_,hn⟩⟩
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hx.le]
  · rintro ⟨z,hz,h⟩ hall
    obtain ⟨n,_,hn⟩ := (return_iff p.w e hz).mp h
    exact hn (hall n)

theorem complete : Complete PiTwo (fun i => GAS (p.F i)) := by
  have hh : (fun i => GAS (p.F i)) = Total :=
    funext fun i => propext ((gas_iff p.w i).trans (p.total i).symm)
  rw [hh]
  exact total_complete

theorem undecidable : ¬ ComputablePred (fun i => GAS (p.F i)) := by
  have hh : (fun i => GAS (p.F i)) = Total :=
    funext fun i => propext ((gas_iff p.w i).trans (p.total i).symm)
  rw [hh]
  exact total_undecidable

end
end Instance
end Plane.Interpolation
