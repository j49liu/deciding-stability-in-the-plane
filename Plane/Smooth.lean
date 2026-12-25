import Plane.FlatProfile

/-! # Third-level completeness with an analytic punctured profile
In the plane the univariate argument is the squared radius. We therefore
sample the interpolant at inverse fourth powers of the radius.
-/
noncomputable section
namespace Plane.Punctured
open Plane.Radial Plane.ODE Interpolation Rates Index Scalar
open scoped ContDiff
variable {R : ℕ → ℕ → Prop} (w : Schedule R) (e : ℕ)

theorem sign (s : ℝ) : 0 ≤ flat w e s := by
  unfold flat
  split
  · exact le_rfl
  · exact positive _ _ _

theorem c1 : ContDiff ℝ 1 (flat w e) :=
  (extension_smooth w e).1.of_le (by simp)

theorem missing {s : ℝ} (hs : 0 < s) : flat w e s = 0 ↔
    ∃ n : ℕ, (s⁻¹)^2 = 2*(n:ℝ)+1 ∧ ¬R e n := by
  rw [flat,ite_eq_right hs.ne']
  exact zeros w e (by positivity)

theorem near_zero :
    (∃ r : ℝ, 0 < r ∧ ∀ s, 0 < s → s < r → 0 < flat w e s) ↔
    Set.Finite {n | ¬R e n} := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨N,hN⟩ := exists_nat_gt ((r⁻¹)^2)
    apply (Set.finite_Iic N).subset
    intro n hn
    by_contra hb
    have hn' : (N:ℝ) < n := by
      exact_mod_cast (show N < n from not_le.mp hb)
    let s := Real.sqrt (2*(n:ℝ)+1)
    have hsq : s^2 = 2*(n:ℝ)+1 := Real.sq_sqrt (by positivity)
    have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hi : r⁻¹ < s := by nlinarith [inv_pos.mpr hr,show 0 ≤ (n:ℝ) by positivity]
    have hb' : s⁻¹ < r := by simpa using (one_div_lt_one_div_of_lt (inv_pos.mpr hr) hi)
    apply (h _ (inv_pos.mpr hs) hb').ne'
    exact (missing w e (inv_pos.mpr hs)).mpr ⟨n,by rw [inv_inv,hsq],hn⟩
  · intro h
    obtain ⟨N,hN⟩ := h.bddAbove
    let r := (2*(N:ℝ)+2)⁻¹
    have hr : 0 < r := by unfold r; positivity
    refine ⟨r,hr,fun s hs hb => lt_of_le_of_ne (sign w e s) ?_⟩
    intro hh
    obtain ⟨n,hn,hm⟩ := (missing w e hs).mp hh.symm
    have hmn : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N from hN hm)
    have hi : 2*(N:ℝ)+2 < s⁻¹ :=
      (lt_inv_comm₀ (by positivity) hs).mpr hb
    nlinarith [show 0 ≤ (N:ℝ) by positivity]

theorem stable_iff :
    Plane.ODE.LS (field (flat w e)) ↔ ¬ Set.Finite {n | ¬ R e n} := by
  rw [stable (c1 w e),← near_zero w e]
  simp only [not_exists,not_and,not_forall,not_lt,exists_prop]

theorem attraction_iff :
    Plane.ODE.LAS (field (-flat w e)) ↔ Set.Finite {n | ¬ R e n} := by
  rw [local_attract (A := -flat w e) (c1 w e).neg,← near_zero w e]
  simp only [Pi.neg_apply,neg_neg_iff_pos]

theorem ls_complete (v : Schedule Universal.U) :
    Complete PiThree (fun i => Plane.ODE.LS (field (flat v i))) := by
  simp only [stable_iff]
  exact coinfinite_complete

theorem las_complete (v : Schedule Universal.U) :
    Complete SigmaThree (fun i => Plane.ODE.LAS (field (-flat v i))) := by
  simp only [attraction_iff]
  exact cofinite_complete

theorem smooth_family :
    ∃ v : Schedule Universal.U, TaylorData (fun _ : Unit => fixed v) ∧
      (∀ e, ContDiff ℝ ∞ (field (flat v e)) ∧ ContDiff ℝ ∞ (field (-flat v e))) ∧
      Complete PiThree (fun i => Plane.ODE.LS (field (flat v i))) ∧
      Complete SigmaThree (fun i => Plane.ODE.LAS (field (-flat v i))) := by
  obtain ⟨v⟩ := schedule Universal.enumerable
  exact ⟨v,fixed_program v,fun i => ⟨regular (extension_smooth v i).1,
    regular (A := -flat v i) (extension_smooth v i).1.neg⟩,ls_complete v,las_complete v⟩

end Plane.Punctured
