import Plane.SectorContact

/-! # Directional derivatives across an analytic arm -/

noncomputable section
namespace Plane.Sector
open Filter Topology

variable {X : ℂ → ℂ} {z : ℂ}

def diff (X : ℂ → ℂ) (v : ℂ) (k : ℕ) (z : ℂ) :=
  iteratedDeriv k (fun u : ℝ => X (z + u • v)) 0

@[simp] theorem diff_zero (X : ℂ → ℂ) (v z : ℂ) : diff X v 0 z = X z := by
  simp [diff]

theorem diff_line (X : ℂ → ℂ) (v : ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun u : ℝ => X (z + u • v)) =
      fun u : ℝ => diff X v k (z + u • v) := by
  ext1 t
  have he := congrFun (iteratedDeriv_comp_const_add k (fun u : ℝ => X (z + u • v)) t) 0
  simpa only [diff, add_smul, ← add_assoc, add_zero] using he.symm

private theorem step (v : ℂ) (k : ℕ) (h : AnalyticAt ℝ (diff X v k) z) :
    diff X v (k+1) z = fderiv ℝ (diff X v k) z v := by
  have hd : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hf : HasFDerivAt (diff X v k) (fderiv ℝ (diff X v k) z) (z + (0:ℝ) • v) := by
    simpa using h.differentiableAt.hasFDerivAt
  unfold diff
  rw [iteratedDeriv_succ, diff_line]
  exact (hf.comp_hasDerivAt 0 hd).deriv

theorem diff_analytic (ha : AnalyticAt ℝ X z) (v : ℂ) (k : ℕ) :
    AnalyticAt ℝ (diff X v k) z := by
  induction k generalizing z with
  | zero => simpa only [show diff X v 0 = X from funext (diff_zero X v)] using ha
  | succ k ih =>
    apply (((ContinuousLinearMap.apply ℝ ℂ v).analyticAt _).comp (ih ha).fderiv).congr
    filter_upwards [ha.eventually_analyticAt] with y hy
    exact (step v k (ih hy)).symm

theorem diff_succ (ha : AnalyticAt ℝ X z) (v : ℂ) (k : ℕ) :
    diff X v (k+1) z = fderiv ℝ (diff X v k) z v :=
  step v k (diff_analytic ha v k)

theorem projected_diff (ha : AnalyticAt ℝ X z) (v : ℂ) (k : ℕ) (L : ℂ →L[ℝ] ℝ) :
    iteratedDeriv k (fun u : ℝ => L (X (z + u • v))) 0 = L (diff X v k z) := by
  let f := fun u : ℝ => X (z + u • v)
  have hf : AnalyticAt ℝ f 0 := ha.comp_of_eq
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (by simp)
  change iteratedDeriv k (L ∘ f) 0 = L (iteratedDeriv k f 0)
  suffices ∀ᶠ t in 𝓝 (0:ℝ), iteratedDeriv k (L ∘ f) t = L (iteratedDeriv k f t) from
    this.self_of_nhds
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : AnalyticAt ℝ (iteratedDeriv k f) 0 := by
      rw [iteratedDeriv_eq_iterate]
      exact hf.iterated_deriv k
    filter_upwards [ih.eventually_nhds,hk.eventually_analyticAt] with t ht ht'
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have he : iteratedDeriv k (L ∘ f) =ᶠ[𝓝 t] L ∘ iteratedDeriv k f := ht
    rw [he.deriv_eq]
    exact (L.hasFDerivAt.comp_hasDerivAt t ht'.differentiableAt.hasDerivAt).deriv

end Plane.Sector
