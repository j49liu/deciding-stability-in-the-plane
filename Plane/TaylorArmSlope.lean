import Plane.TaylorAlgDiff
import Plane.ArmPick
import Plane.ArmQueryJet

/-! # Integer directions and real derivatives on Taylor programs -/
noncomputable section
namespace Plane.Foliate.TaylorArm
open Euler.Net Filter Topology AlgebraicSeries
open Escape (coords)
open Chain (slope)
open Resolve (Expansion Jet)
open TaylorAlg (Named)
open BlowupJet (machine)

variable {A : Jet} {X : ℂ → ℂ} {e : ℕ}

theorem pick (hf : Expansion A (pointField X)) (ha : AnalyticAt ℝ X 0) (hn : A ≠ 0) :
    ∃ s m : ℕ, Sector.diff X (slope s) m 0 ≠ 0 := by
  by_contra! hall
  apply hn
  funext ⟨i,j⟩ k
  let n := i+j
  have hv (s : ℕ) (_ : s < n+1) :
      ∑ l ∈ Finset.range (n+1), (s:ℝ)^l * A (n-l,l) k =
      ∑ l ∈ Finset.range (n+1), (s:ℝ)^l * 0 := by
    simp only [mul_zero,Finset.sum_const_zero]
    let L : ℂ →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp coords.toContinuousLinearMap
    have he := Sector.projected_diff ha (slope s) n L
    rw [hall,map_zero] at he
    have hx (t : ℝ) : (0:ℂ) + t • slope s = coords.symm (Chain.ray s t) := by
      apply Complex.ext <;> simp [Chain.ray,Chain.slope]
    simp only [hx] at he
    exact (mul_eq_zero.mp ((Chain.ray_deriv hf s k n).symm.trans he)).resolve_left (by positivity)
  simpa [n] using Chain.grid (n := n) (u := fun l => A (n-l,l) k)
    (v := fun _ => 0) hv (j := j) (by unfold n; omega)

def comp (X : ℂ → ℂ) (k : Fin 2) (z : Pt) := pointField X z k

theorem component (he : Coefficients machine e A) (hf : Expansion A (pointField X)) (k : Fin 2) :
    Named (TaylorShear.deriv e k 0) (comp X k) := by
  obtain ⟨J,hJ⟩ := BlowupLift.Taylor.of_analytic (TaylorShear.vertical_analytic hf k 0)
  refine ⟨J,_,TaylorShear.deriv_coeff he hf hJ,hJ,?_⟩
  filter_upwards with z
  have hz : (![z 0,z 1] : Pt) = z := by funext i; fin_cases i <;> rfl
  simp [TaylorShear.vertical,comp,hz]

theorem combine (D : ℂ →L[ℝ] ℂ) (w : ℂ) (k : Fin 2) :
    coords (D (coords.symm ![1,0])) k * coords w 0 +
      coords (D (coords.symm ![0,1])) k * coords w 1 = coords (D w) k := by
  have he : coords w 0 • coords.symm ![1,0] + coords w 1 • coords.symm ![0,1] = w := by
    apply Complex.ext <;> simp
  calc
    _ = coords (D (coords w 0 • coords.symm ![1,0] + coords w 1 • coords.symm ![0,1])) k := by
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    _ = _ := by rw [he]


theorem differential (ha : AnalyticAt ℝ X 0) (k : Fin 2) :
    ∀ᶠ z in 𝓝 (0:Pt), ∀ w : ℂ,
      deriv (fun x => comp X k ![x,z 1]) (z 0) * coords w 0 +
      deriv (fun y => comp X k ![z 0,y]) (z 1) * coords w 1 =
      coords (fderiv ℝ X (coords.symm z) w) k := by
  have ht : Tendsto coords.symm (𝓝 0) (𝓝 0) := by
    simpa using (coords.symm.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually ha.eventually_analyticAt] with z h w
  have hh {f : ℝ → Pt} {d : Pt} {a : ℝ} (hf : HasDerivAt f d a) (he : f a = z) :
      deriv (fun t => comp X k (f t)) a = coords (fderiv ℝ X (coords.symm z) (coords.symm d)) k := by
    let L : ℂ →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp coords.toContinuousLinearMap
    subst z
    exact (L.hasFDerivAt.comp_hasDerivAt a
      (h.differentiableAt.hasFDerivAt.comp_hasDerivAt a
      (coords.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt a hf))).deriv
  have hx : HasDerivAt (fun x : ℝ => (![x,z 1] : Pt)) ![1,0] (z 0) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id' _
    · exact hasDerivAt_const _ _
  have hy : HasDerivAt (fun y : ℝ => (![z 0,y] : Pt)) ![0,1] (z 1) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' _
  have hc : (![z 0,z 1] : Pt) = z := by funext i; fin_cases i <;> rfl
  rw [hh hx hc,hh hy hc]
  exact combine _ _ _

end Plane.Foliate.TaylorArm
