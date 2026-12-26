import Plane.ArmTransverse
import Plane.MarkPart
import Plane.ProbeCoords

/-! # Chain expressions for directional derivatives and tangency tests -/

noncomputable section
namespace Plane.Chain
open Euler.Net Filter Topology
open Escape (coords)

def slope (s : ℕ) := (⟨1,(s:ℝ)⟩ : ℂ)

def jetTerm (e s n : ℕ) (k : Fin 2) := steps e s (field e k) n

def matrixTerm (e s n : ℕ) (k : Fin 2) :=
  times (dx e (jetTerm e s n k)) (jetTerm e s (n+1) 0) ++
  times (dy e (jetTerm e s n k)) (jetTerm e s (n+1) 1)

variable {e : ℕ} {v : ℕ → Pt → ℝ} {X : ℂ → ℂ}

private theorem at_zero : Tendsto coords (𝓝 (0:ℂ)) (𝓝 0) := by
  simpa using (coords.continuousAt (x := 0)).tendsto

theorem slope_ray (s : ℕ) : coords.symm (ray s 1) = slope s := by
  apply Complex.ext <;> simp [ray, slope]

private theorem eval_line {p : Poly} {k : Fin 2} {z : ℂ} {a : ℝ} {α : ℝ → Pt} {d : Pt}
    (hx : AnalyticAt ℝ X z)
    (he : ∀ᶠ w in 𝓝 z, eval v p (coords w) = coords (X w) k)
    (hd : HasDerivAt α d a) (hc : α a = coords z) :
    HasDerivAt (fun t => eval v p (α t)) (coords (fderiv ℝ X z (coords.symm d)) k) a := by
  let L : ℂ →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp coords.toContinuousLinearMap
  let β := coords.symm ∘ α
  have hb : HasDerivAt β (coords.symm d) a :=
    coords.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt a hd
  have h0 : β a = z := by simp [β,hc]
  have hf : HasFDerivAt X (fderiv ℝ X z) (β a) := h0.symm ▸ hx.differentiableAt.hasFDerivAt
  have ht : Tendsto β (𝓝 a) (𝓝 z) := h0 ▸ hb.continuousAt.tendsto
  apply (L.hasFDerivAt.comp_hasDerivAt a (hf.comp_hasDerivAt a hb)).congr_of_eventuallyEq
  filter_upwards [ht.eventually he] with t ht'
  change eval v p (α t) = coords (X (β t)) k
  rw [← ht']
  simp [β]

theorem jetTerm_correct (hv : System e v)
    (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, pointField X z k = value (fun i => v i z) (field e k))
    (hx : AnalyticAt ℝ X 0) (s n : ℕ) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ k, eval v (jetTerm e s n k) (coords z) =
      coords (Sector.diff X (slope s) n z) k := by
  apply eventually_all.mpr
  intro k
  induction n with
  | zero =>
    filter_upwards [at_zero.eventually he] with z hz
    rw [Sector.diff_zero, ← pointField_coords]
    exact (hz k).symm
  | succ n ih =>
    filter_upwards [ih.eventually_nhds, hx.eventually_analyticAt,
      at_zero.eventually (hv.direction (jetTerm e s n k) s)] with z he' hz hd
    have h := hd.unique (eval_line (Sector.diff_analytic hz (slope s) n) he'
      (shifted (coords z) s) (by simp [ray_zero]))
    rw [slope_ray] at h
    rw [Sector.diff_succ hz]
    simpa only [jetTerm, steps, Function.iterate_succ_apply'] using h

private theorem combine (D : ℂ →L[ℝ] ℂ) (w : ℂ) (k : Fin 2) :
    coords (D (coords.symm ![1,0])) k * coords w 0 +
      coords (D (coords.symm ![0,1])) k * coords w 1 = coords (D w) k := by
  have he : coords w 0 • coords.symm ![1,0] + coords w 1 • coords.symm ![0,1] = w := by
    apply Complex.ext <;> simp
  calc
    _ = coords (D (coords w 0 • coords.symm ![1,0] + coords w 1 • coords.symm ![0,1])) k := by
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    _ = _ := by rw [he]

private theorem eval_matrix (hv : System e v) {p : Poly} {k : Fin 2}
    (hx : AnalyticAt ℝ X 0)
    (he : ∀ᶠ w in 𝓝 (0:ℂ), eval v p (coords w) = coords (X w) k) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ w : ℂ, eval v (dx e p) (coords z) * coords w 0 +
      eval v (dy e p) (coords z) * coords w 1 = coords (fderiv ℝ X z w) k := by
  filter_upwards [he.eventually_nhds,hx.eventually_analyticAt,at_zero.eventually (hv.dx p 1),
    at_zero.eventually (hv.dy p 1)] with z he' ha h₀ h₁
  have hx' : HasDerivAt (fun x : ℝ => (![x,coords z 1] : Pt)) ![1,0] (coords z 0) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id' _
    · exact hasDerivAt_const _ _
  have hy' : HasDerivAt (fun y : ℝ => (![coords z 0,y] : Pt)) ![0,1] (coords z 1) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' _
  have hc : (![coords z 0, coords z 1] : Pt) = coords z := by
    funext i
    fin_cases i <;> rfl
  rw [Function.iterate_one,iteratedDeriv_one,(eval_line ha he' hx' hc).deriv] at h₀
  rw [Function.iterate_one,iteratedDeriv_one,(eval_line ha he' hy' hc).deriv] at h₁
  intro w
  rw [h₀,h₁]
  exact combine _ _ _

theorem matrixTerm_correct (hv : System e v)
    (he : ∀ᶠ z in 𝓝 (0:Pt), ∀ k, pointField X z k = value (fun i => v i z) (field e k))
    (hx : AnalyticAt ℝ X 0) (s n : ℕ) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ k, eval v (matrixTerm e s n k) (coords z) =
      coords (fderiv ℝ (Sector.diff X (slope s) n) z (Sector.diff X (slope s) (n+1) z)) k := by
  apply eventually_all.mpr
  intro k
  have h := eval_matrix hv (Sector.diff_analytic hx (slope s) n)
    (eventually_all.mp (jetTerm_correct hv he hx s n) k)
  filter_upwards [h,jetTerm_correct hv he hx s (n+1)] with z hm hj
  rw [← hm]
  simp only [← hj,eval,matrixTerm,value_append,times_value]

end Plane.Chain
